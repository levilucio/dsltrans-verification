"""Run from this directory with Python 3.12. See README for the experimental boundary."""
import argparse
from copy import deepcopy
import csv
from dataclasses import asdict
from itertools import product
import json
from pathlib import Path
import re
import sqlite3

import fixtures as fx

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
Model, parse, execute = fx.load_engine(ROOT)
from dsltrans.expr_runtime import RuntimeExprEvaluator

FILES = ['pn2sc_init', 'uml2java', 'class2relational']
PAIRS = {'PN': ('Petri','Chart'), 'UJ': ('UMLConcrete','JavaASTConcrete'),
         'JR': ('JavaASTConcrete','RelationalDB')}
OUT = HERE / 'generated'


def save(name, value):
    (OUT / name).write_text(value.rstrip()+'\n', encoding='utf-8')


def dictionary(mm):
    """No transformation rules, examples, sentence patterns or name heuristics."""
    classes = {}
    for c in mm.classes:
        attrs = {}
        parent = c
        while parent:
            for a in parent.attributes:
                attrs.setdefault(a.name, dict(declared=parent.name, **asdict(a)))
            parent = mm.class_by_id.get(parent.parent)
        extent = sorted(mm.class_by_id[t].name for t in mm.get_subtypes(c.id)
                        if not mm.class_by_id[t].is_abstract)
        classes[c.name] = dict(abstract=c.is_abstract, parent=c.parent,
                               concrete=extent, attributes=attrs)
    arcs = []
    for a in mm.associations:
        for rev in (False, True):
            start, end = a.source_class, a.target_class
            if rev:
                start, end = end, start
            arcs.append(dict(name=a.name, reverse=rev, start=mm.class_by_id[start].name,
                             end=mm.class_by_id[end].name, containment=a.is_containment,
                             bounds=list(a.source_mult if rev else a.target_mult)))
    return dict(name=mm.name, classes=classes, arcs=arcs,
                enums={e.name:list(e.literals) for e in mm.enums})


def candidates(d, start, end):
    return [a for a in d['arcs'] if all(
        set(d['classes'][requested]['concrete']) <= set(d['classes'][declared]['concrete'])
        for requested, declared in [(start,a['start']), (end,a['end'])])]


def forward(d, start, end, relation):
    arcs = [a for a in candidates(d,start,end) if not a['reverse'] and a['name']==relation]
    if len(arcs)!=1:
        raise ValueError((start,relation,end))
    return arcs[0]


# Deliberately restricted replay of the editor's successful "With names" clauses.
# Positive input/outgoing association roles are written from the endpoint on the left.
FORM = re.compile(
    r'Every (\w+) (\w+)(?: where (\w+) (==|>) (true|false|\d+))?'
    r'(?:, linked from (\w+) (\w+) by (\w+),)? becomes (\w+) (\w+)'
    r'(?:, linked from (\w+) of (\w+) by (\w+))?\.'
)


def bind(key, sentence, src, tgt):
    m = FORM.fullmatch(sentence)
    if not m:
        raise ValueError(sentence)
    s,x,attr,op,val,a,u,edge,t,y,b,origin,link = m.groups()
    if s not in src['classes'] or t not in tgt['classes']:
        raise ValueError((s,t))
    where = ''
    if attr:
        kind = src['classes'][s]['attributes'][attr]['type']
        if (kind,op,val) not in [('Bool','==','true'),('Bool','==','false'),('Int','>','1')]:
            raise ValueError('outside the tested guard fragment')
        where = f' where {x}.{attr} {op} {val}'
    pre = [f'any {x} : {s}{where}']
    post = [f'{y} : {t}', f'{y} <--trace-- {x}']
    if edge:
        forward(src,a,s,edge)
        assert u!=x
        pre = [f'any {u} : {a}', *pre, f'direct l1 : {edge} -- {u}.{x}']
    if link:
        forward(tgt,b,t,link)
        assert origin in (x,u)
        post = [f'w : {b}', post[0], f'w <--trace-- {origin}', post[1], f'l2 : {link} -- w.{y}']
    lines = [f'property {key} {{','  precondition {', *('    '+v for v in pre),
             '  }','  postcondition {', *('    '+v for v in post),'  }','}']
    return '\n'.join(lines)


def p3(src,tgt,place,owner,basic,rel):
    """Instantiate a separate CDSE extension, deriving the all-children extent."""
    assert place in src['classes']
    arc = forward(tgt,owner,basic,rel)
    assert arc['containment']
    child = arc['end']
    pre = f'any X : {place}'
    first = lambda k: f'Y : {k}\nY <--trace-- X'
    def block(n,p,c):
        return f'property CDSE{n} {{\nprecondition {{\n{p}\n}}\npostcondition {c}\n}}'
    def count(k):
        return 'exactly 1 Y {\n'+first(k)+'\n}'
    def member(k,v,trace):
        return (f'exactly 1 {v} {{\n{v} : {k}\nO : {owner}\no0 : {rel} -- O.{v}\n'
                + (f'{v} <--trace-- P\n' if trace else '')+'O <--trace-- P\n}')
    return '\n\n'.join([
        block(1,pre,count(basic)),block(2,pre,count(owner)),
        block(3,f'any A : {place}\nany B : {place}',
              f'absent {{\nO : {owner}\nO <--trace-- A\nO <--trace-- B\n}}'),
        block(4,f'any P : {place}',member(basic,'B',True)),
        block(5,f'any P : {place}',member(child,'S',False))])


def matches(d, model, pattern):
    """Injective concrete matches for just the direct, positive patterns emitted here."""
    assert pattern.constraint is None
    ids = [e.id for e in pattern.elements]
    choices = [[i for i,n in model.nodes.items()
                if n.class_name in d['classes'][e.class_type]['concrete']]
               for e in pattern.elements]
    for values in product(*choices):
        if len(set(values))!=len(values):
            continue
        env = dict(zip(ids,values))
        if not all(model.has_edge(l.assoc_type,env[l.source],env[l.target]) for l in pattern.links):
            continue
        ctx = {f'{i}.{a}':v for i,k in env.items() for a,v in model.nodes[k].attrs.items()}
        if all(getattr(e,'where_clause',None) is None or
               RuntimeExprEvaluator(env=ctx).eval(e.where_clause) for e in pattern.elements):
            yield env


def judge(pair, inputs, outputs, prop):
    """All pre-bindings need a compatible joint witness or the specified distinct root count."""
    source, target = pair
    bindings = list(matches(source,inputs,prop.precondition))
    witnesses = list(matches(target,outputs,prop.postcondition))
    card = prop.cardinality
    for pre in bindings:
        if any(inputs.has_edge(e.assoc_type,pre[e.source],pre[e.target]) for e in prop.without):
            continue
        found = [post for post in witnesses if all(
            post[y] in outputs.get_traced_targets(pre[x]) for y,x in prop.postcondition.trace_links)]
        n = len({v[card.root] for v in found}) if card and card.root else len(found)
        if not (card.accepts(n) if card else n>0):
            return False
    return True


def terms(mm):
    return ({c.name for c in mm.classes} | {a.name for c in mm.classes for a in c.attributes}
            | {a.name for a in mm.associations})


def rename(text,mapping):
    return re.sub(r'\b[A-Za-z_]\w*\b',lambda m:mapping.get(m[0],m[0]),text)


def prepare():
    specs, metamodels, raw = {}, {}, {}
    for tag,name in zip(PAIRS,FILES,strict=True):
        text = (ROOT/'examples'/(name+'_concrete.dslt')).read_text()
        specs[tag] = parse(text)
        for mm in specs[tag].metamodels:
            if mm.name in PAIRS[tag]:
                metamodels[mm.name] = mm
        raw[tag] = text.split('transformation '+specs[tag].transformations[0].name+' :')[0]
    # The relational example starts from a class diagram. Reuse its target only.
    raw['JR'] = ('metamodel JavaASTConcrete '+raw['UJ'].split('metamodel JavaASTConcrete ')[1]
                 +'\nmetamodel RelationalDB '+raw['JR'].split('metamodel RelationalDB ')[1])
    ds = {k:dictionary(v) for k,v in metamodels.items()}
    for k,d in ds.items():
        save(k+'.json',json.dumps(d,indent=2,sort_keys=True))
    pairs = {k:(ds[a],ds[b]) for k,(a,b) in PAIRS.items()}
    # Extra observation from a separately declared annotation adapter.
    plus = raw['JR'].replace('isTransient: Bool','isTransient: Bool hasManyToOne: Bool hasTransient: Bool')
    assert plus!=raw['JR']
    variants = {**raw, 'JRplus':plus}
    with (HERE/'sentences.tsv').open() as f:
        rows = list(csv.DictReader(f,delimiter='\t'))
    props = {}
    for key,text in variants.items():
        mm = parse(text).metamodels
        pair = tuple(map(dictionary,mm))
        if key=='JRplus':
            pairs[key] = pair
        else:
            assert pair==pairs[key]
        names = sorted(terms(mm[0])|terms(mm[1]))
        mask = {s:f'Z{i:03}' for i,s in enumerate(names)}
        restore = {v:k for k,v in mask.items()}
        anon = tuple(map(dictionary,parse(rename(text,mask)).metamodels))
        blocks = []
        for row in rows:
            name,sentence = row['id'],row['sentence']
            domain = 'JRplus' if name.endswith('plus') else name[:2]
            if key!=domain:
                continue
            if key=='JRplus':
                try:
                    bind(name,sentence,*pairs['JR'])
                except KeyError as err:
                    assert err.args==('hasManyToOne',)
                else:
                    raise AssertionError('undeclared guard accepted')
            code = bind(name,sentence,*pair)
            assert rename(bind(name,rename(sentence,mask),*anon),restore)==code
            blocks.append(code)
        code = '\n\n'.join(blocks)
        save(key+'.dslt',code)
        props.update({pr.name:pr for pr in parse(code).properties})
    assert len(props)==len(rows)
    roles = ('Place','OrState','Basic','contains')
    added = p3(*pairs['PN'],*roles)
    expected = parse((HERE.parent/'patterns/results/pn2sc_init.dslt').read_text()).properties[:5]
    assert parse(added).properties==expected
    save('P3.dslt',added)
    # Check the regression at the level of roles as well as file contents.
    choices=candidates(ds['Chart'],'OrState','HyperEdge')
    assert {(a['name'],a['reverse']) for a in choices}=={('next',False),('next',True),('contains',False)}
    assert len([a for a in choices if a['name']=='next'])==2
    for wrong in [('Petri','Place','Transition','outputArc'),('Chart','Basic','OrState','contains')]:
        try:
            forward(ds[wrong[0]],*wrong[1:])
        except ValueError:
            continue
        raise AssertionError('ill-typed navigation accepted')
    with (HERE/'readings.md').open() as fh:
        labels=[line.split('|')[1].strip() for line in fh if re.match(r'^\| (PN|UJ|JR)\d\d ',line)
                and '| Direct |' in line]
    assert set(labels)=={k[:4] for k in props if not k.startswith('JR') and 'weak' not in k}

    print('Structural inventory (classes, declared attributes, associations)')
    for k,mm in metamodels.items():
        print(k,len(mm.classes),sum(len(c.attributes) for c in mm.classes),len(mm.associations))
    print(len(props),'named patterns rebound after identifier renaming. P3 matches all five reference ASTs.')
    return specs,pairs,props,expected


def without(model, rel, targets=None):
    out=model.snapshot()
    out.edges={e for e in out.edges if e.assoc_name!=rel or
               (targets is not None and e.target_id not in targets)}
    return out


def nets(spec,pair,props,extended):
    def cases(model,out,ids):
        return [judge(pair,model,out,props[k]) for k in ids]
    arcs=[('inputArc','p','t'),('inputArc','q','t'),('outputArc','t','p'),('outputArc','t','q')]
    inverse=parse((HERE.parent/'patterns/results/pn2sc_init.dslt').read_text()).properties[-2:]
    assert [a.name for a in inverse]==['CDSE10','CDSE11']
    passed=exact=0
    for bits in range(16):
        m=Model()
        for key,t in [('n','Net'),('p','Place'),('q','Place'),('t','Transition')]:
            fx.node(m,key,t)
        for k in 'pq':
            m.add_edge('places','n',k)
        m.add_edge('transitions','n','t')
        for i,edge in enumerate(arcs):
            if bits>>i & 1:
                m.add_edge(*edge)
        fx.check_fixture(spec.metamodels[0],m)
        original,_=execute(spec.transformations[0],m)
        fx.check_fixture(spec.metamodels[1],original)
        def rep(k):
            v,=original.get_traced_targets(k,'HyperEdge' if k=='t' else 'OrState')
            return v
        assert all(cases(m,original,['PN01','PN03weak','PN04','PN07','PN08']))
        assert all(judge(pair,m,original,p) for p in extended)
        for key,src,typ in [('PN01','p','Basic'),('PN04','t','HyperEdge')]:
            missing=original.snapshot()
            missing.traces={tr for tr in missing.traces if not (tr.source_id==src and
                            missing.nodes[tr.target_id].class_name==typ)}
            assert not judge(pair,m,missing,props[key])
        extra=original.snapshot()
        extra.add_edge('contains',rep('p'),rep('t'))
        fx.check_fixture(spec.metamodels[1],extra)
        assert judge(pair,m,extra,props['PN03weak'])
        assert [p.name for p in extended if not judge(pair,m,extra,p)]==['CDSE5']
        ends=[(rep(x),rep(y)) for _,x,y in arcs]
        assert [original.has_edge('next',u,v) for u,v in ends]==[bool(bits>>i&1) for i in range(4)]
        for target in range(16):
            changed=without(original,'next')
            for i,(u,v) in enumerate(ends):
                if target>>i & 1:
                    changed.add_edge('next',u,v)
            fx.check_fixture(spec.metamodels[1],changed)
            ok=all(cases(m,changed,['PN07','PN08']))
            assert ok==(bits & target==bits)
            passed+=ok
            stronger=ok and all(judge(pair,m,changed,p) for p in inverse)
            assert stronger==(target==bits)
            exact+=stronger
    assert (passed,exact)==(81,16)
    print('PN: 16 executions, 256 incidence pairs. Positive preservation accepts',passed,
          'including',passed-exact,'with extra arcs. Exact incidence accepts',exact)
    print('PN: all 16 extra-child outputs pass positive containment and fail only CDSE5.')


def uml(spec,pair,props):
    roles=[('UJ04','departments','FieldDeclaration','bodyDeclarations'),
           ('UJ09c','pay','MethodDeclaration','bodyDeclarations'),
           ('UJ09i','work','MethodDeclaration','bodyDeclarations'),
           ('UJ12','lit','EnumConstant','enumConstants')]
    for upper in [1,2,3]:
        m=fx.uml(Model,upper)
        for i,kind in [('i','Interface'),('en','Enumeration')]:
            fx.node(m,i,kind,name=i)
            m.add_edge('packagedElement','pkg',i)
        for op,owner,rel in [('pay','Employee','ownedOperation'),('work','i','interfaceOperation')]:
            fx.node(m,op,'Operation',name=op,visibility='public',isStatic=False,
                    isAbstract=owner=='i',isQuery=False)
            m.add_edge(rel,owner,op)
        fx.node(m,'lit','EnumerationLiteral',name='L')
        m.add_edge('ownedLiteral','en','lit')
        fx.check_fixture(spec.metamodels[0],m)
        out,_=execute(spec.transformations[0],m)
        # Experimental operator outside the live grammar. Require a witness
        # and copy the value to every representative in the chosen role.
        for src_type, target_type, attr, src in [
                ('Class','ClassDeclaration','isAbstract','Employee'),
                ('Property','FieldDeclaration','name','departments'),
                ('Property','FieldDeclaration','isStatic','departments')]:
            def copies(output):
                left=pair[0]['classes'][src_type]['attributes'][attr]
                right=pair[1]['classes'][target_type]['attributes'][attr]
                assert left['type']==right['type']
                for x,node in m.nodes.items():
                    if node.class_name not in pair[0]['classes'][src_type]['concrete']:
                        continue
                    targets=output.get_traced_targets(x,target_type)
                    if not targets or any(output.nodes[y].attrs[attr]!=node.attrs[attr] for y in targets):
                        return False
                return True
            assert copies(out)
            mutant=deepcopy(out)
            target=out.get_traced_targets(src,target_type)[0]
            prev=mutant.nodes[target].attrs[attr]
            mutant.nodes[target].attrs[attr]=not prev if isinstance(prev,bool) else 'different'
            assert not copies(mutant)
            assert all(judge(pair,m,mutant,props[k]) for k,*_ in roles)
        for key,src,kind,rel in roles:
            targets=out.get_traced_targets(src,kind)
            assert targets and judge(pair,m,out,props[key])
            changed=without(out,rel,targets)
            if key!='UJ12':
                wrong,=out.get_traced_targets('Department','ClassDeclaration')
                for t in targets:
                    changed.add_edge(rel,wrong,t)
            assert not judge(pair,m,changed,props[key])
        fields=out.get_traced_targets('departments','FieldDeclaration')
        assert len(fields)==(1 if upper==1 else 2)
        if upper>1:
            scalar=out.snapshot()
            arrays={f for f in fields if any(out.nodes[t].attrs['isArray']
                                             for t in fx.links(out,f,'fieldType'))}
            assert len(arrays)==1
            scalar.traces={t for t in scalar.traces if t.target_id not in arrays}
            assert judge(pair,m,scalar,props['UJ07weak'])
            assert judge(pair,m,scalar,props['UJ04'])
    print('UJ: 9 attribute mutations escape all four link clauses. A copy operator detects 9/9.')
    print('UJ: 3 executions. All 12 owner checks pass and all 12 disrupted owners are detected.')
    print('UJ: both upper > 1 cases still pass the guarded field check after dropping the array trace.')


JAVA = """import java.lang.annotation.*;
import java.lang.reflect.*;
// Local markers for this fixture, not a persistence provider.
@Retention(RetentionPolicy.RUNTIME) @interface ManyToOne {}
@Retention(RetentionPolicy.RUNTIME) @interface Transient {}
class Department { int code; }
class Employee {
  int code;
  @ManyToOne Department home;
  transient int scratch;
  @Transient int temp;
  public static void main(String[] args) {
    for (Class<?> c : new Class[]{Employee.class, Department.class})
      for (Field f : c.getDeclaredFields())
        System.out.println(c.getName()+" "+f.getName()+" "+f.getType().getName()+" "+
          Modifier.isTransient(f.getModifiers())+" "+f.isAnnotationPresent(Transient.class)+" "+
          f.isAnnotationPresent(ManyToOne.class));
  }
}
"""


def relational(pairs,props):
    facts=fx.compile_java({'Employee.java':JAVA},run=True)
    source=Model()
    tables={'Employee':'T1','Department':'T2'}
    for cls in tables:
        fx.node(source,cls,'ClassDeclaration',name=cls)
    for line in facts.splitlines():
        cls,name,typ,transient,ann,many=line.split()
        key=cls+'.'+name
        fx.node(source,key,'FieldDeclaration',name=name,isStatic=False,
                isTransient=transient=='true',hasTransient=ann=='true',hasManyToOne=many=='true')
        source.add_edge('bodyDeclarations',cls,key)
        if many=='true':
            expected=tables[typ]
    assert expected=='T2'
    # Observe SQLite tables and links. Fixture correspondences come from the
    # declared role, independently of the FK owner and referenced table.
    for owner,end in product(['T1','T2'],repeat=2):
        out=Model()
        with sqlite3.connect(':memory:') as db:
            db.execute('PRAGMA foreign_keys=ON')
            for table in tables.values():
                body='id INTEGER PRIMARY KEY'
                if table=='T1' or table==owner:
                    body+=', ref INTEGER'
                if table==owner:
                    body+=f', FOREIGN KEY(ref) REFERENCES {end}(id)'
                db.execute(f'CREATE TABLE {table}({body})')
            for cls,table in tables.items():
                fx.node(out,table,'Table',name=table)
                out.add_trace(cls,table)
                for col in db.execute(f'PRAGMA table_info({table})'):
                    name=col[1]
                    k=table+'.'+name
                    fx.node(out,k,'Column',name=name,type=col[2])
                    out.add_edge('columns',table,k)
                    if name=='id':
                        out.add_trace(cls+'.code',k)
                    elif table=='T1':
                        out.add_trace('Employee.home',k)
                for row in db.execute(f'PRAGMA foreign_key_list({table})'):
                    assert row[3:5]==('ref','id')
                    fx.node(out,'fk','ForeignKey',name='fk',referencedTable=row[2])
                    out.add_edge('foreignKeys',table,'fk')
                    out.add_trace('Employee.home','fk')
        for key in ['JR05all','JR05guard']:
            assert not judge(pairs['JR'],source,out,props[key])
        plain=source.snapshot()
        plain.nodes={k:v for k,v in source.nodes.items() if '.' not in k or k.endswith('.code')}
        plain.edges={e for e in plain.edges if e.target_id in plain.nodes}
        assert judge(pairs['JR'],plain,out,props['JR05all'])
        moved=without(out,'columns',{'T1.id'})
        moved.add_edge('columns','T2','T1.id')
        assert not judge(pairs['JR'],plain,moved,props['JR05all'])
        fk_ok=judge(pairs['JRplus'],source,out,props['JR09plus'])
        key_ok=out.nodes['fk'].attrs['referencedTable']==expected
        assert fk_ok==(owner=='T1') and key_ok==(end=='T2')
        print('JR: owner',owner,'endpoint',end,'JR09plus',fk_ok,'independent endpoint check',key_ok)
    print('JR: both broad clauses fail on the mixed source. Plain-field owner checks pass on all four targets.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    cli=argparse.ArgumentParser()
    cli.add_argument('--extract',type=Path,metavar='FILE',
                     help='write structural dictionaries for a DSLTrans specification to stdout and exit')
    cli.add_argument('--controls',action='store_true',help='also run the earlier JDK and SQLite controls')
    args=cli.parse_args()
    if args.extract:
        models=parse(args.extract.read_text(encoding='utf-8')).metamodels
        print(json.dumps([dictionary(mm) for mm in models],indent=2,sort_keys=True))
        raise SystemExit
    OUT.mkdir(exist_ok=True)
    specs,pairs,props,extended=prepare()
    nets(specs['PN'],pairs['PN'],props,extended)
    uml(specs['UJ'],pairs['UJ'],props)
    relational(pairs,props)
    if args.controls:
        fx.study_uml((Model,parse,execute),(ROOT/'examples/uml2java_concrete.dslt').read_text())
        fx.study_resolution()
        fx.study_sql()
    print('All checks passed.')

