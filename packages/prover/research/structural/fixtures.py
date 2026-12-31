"""Concrete controls adapted from the December 14 study. No SMT dependency."""
import itertools
from pathlib import Path
import sqlite3
import subprocess
import tempfile
import sys
import types

def load_engine(root):
    # Skip the package initializer, which also loads the optional symbolic path.
    package = types.ModuleType("dsltrans")
    package.__path__ = [str(root/"src"/"dsltrans")]
    sys.modules["dsltrans"] = package
    from dsltrans.concrete_model import ConcreteModel
    from dsltrans.parser import parse_dsltrans
    from dsltrans.runtime_engine import execute_transformation
    return ConcreteModel, parse_dsltrans, execute_transformation

def node(m, key, node_type, **attrs):
    m.ensure_node(key, node_type).attrs.update(attrs)

def links(m, key, relation):
    return sorted(e.target_id for e in m.edges if e.source_id == key and e.assoc_name == relation)

def check_fixture(mm, m):
    """Check edge typing, both end bounds, declared attributes and containment in these inputs."""
    def instances(kind):
        return {k for k,n in m.nodes.items() if mm.class_by_name[n.class_name].id in mm.get_subtypes(kind)}
    parent = {}
    for key, n in m.nodes.items():
        c = mm.class_by_name[n.class_name]
        assert not c.is_abstract
        attrs = set()
        while c:
            attrs.update(a.name for a in c.attributes)
            c = mm.class_by_id.get(c.parent)
        assert set(n.attrs)==attrs, (key,attrs,n.attrs)
    for e in m.edges:
        a = mm.assoc_by_name[e.assoc_name]
        assert e.source_id in instances(a.source_class) and e.target_id in instances(a.target_class)
        if a.is_containment:
            assert e.target_id not in parent
            parent[e.target_id] = e.source_id
    for k in m.nodes:
        seen = set()
        while k in parent:
            assert k not in seen
            seen.add(k)
            k = parent[k]
    # smt_direct.py, _add_source_mandatory_participation: mandatory containment
    # roles targeting the same class are alternatives, with a single parent.
    for a in mm.associations:
        for reverse in [False, True]:
            lo,hi = a.source_mult if reverse else a.target_mult
            for k in instances(a.target_class if reverse else a.source_class):
                count = sum(e.assoc_name == a.name and
                            (e.target_id if reverse else e.source_id)==k for e in m.edges)
                if reverse and a.is_containment and lo==1:
                    alternatives={b.name for b in mm.associations if b.is_containment
                                  and b.target_class==a.target_class and b.source_mult[0]>=1}
                    assert sum(e.target_id==k and e.assoc_name in alternatives for e in m.edges)==1
                    continue
                assert lo<=count and (hi is None or count<=hi), (a.name,k,count,lo,hi)

def uml(Model, upper):
    m = Model()
    node(m,'root','Model',name='Company')
    node(m,'pkg','Package',name='orgunit')
    m.add_edge('rootPackages','root','pkg')
    for name in ['Employee','Department']:
        node(m,name,'Class',name=name,isAbstract=False,isFinal=False,
             priority=1,layerTag='domain',kind='Entity')
        m.add_edge('packagedElement','pkg',name)
    node(m,'a','Association',name='Staffing',isDerived=False)
    for name,owner,kind,limit in [('departments','Employee','Department',upper),
                                  ('lead','Department','Employee',1)]:
        node(m,name,'Property',name=name,visibility='private',isStatic=False,
             isDerived=False,isReadOnly=False,isOrdered=True,isUnique=True,
             lower=0,upper=limit,defaultValue='')
        m.add_edge('ownedAttribute',owner,name)
        m.add_edge('memberEnd','a',name)
        m.add_edge('type',name,kind)
    return m

def compile_java(files, expected=True, run=False):
    with tempfile.TemporaryDirectory() as temp:
        base=Path(temp)
        for path, body in files.items():
            f=base/path
            f.parent.mkdir(exist_ok=True,parents=True)
            f.write_text(body)
        result=subprocess.run(['java','-m','jdk.compiler/com.sun.tools.javac.Main',
                               '-proc:none','-XDrawDiagnostics','-d','.',*files],
                              cwd=base,capture_output=True,text=True)
        if expected:
            assert result.returncode==0, result.stderr
        else:
            assert result.returncode and 'compiler.err.already.defined' in result.stderr, result.stderr
        if run:
            return subprocess.check_output(['java','-cp','.', 'Employee'],cwd=base,text=True).strip()

def study_uml(engine, text):
    Model, parse, execute = engine
    # A diagnostic variant, not a proposed general patch for UML multiplicity.
    start=text.index('rule Property2Field {')
    control=text[:start]+text[start:].replace('any prop : Property\n','any prop : Property where prop.upper <= 1\n',1)
    assert control!=text
    for label, src, upper, expected in [('baseline',text,1,[0]),('baseline',text,2,[0,1]),
                                       ('baseline',text,3,[0,1]),('guard',control,1,[0]),
                                       ('guard',control,2,[1]),('guard',control,3,[1])]:
        spec=parse(src)
        m=uml(Model,upper)
        check_fixture(spec.metamodels[0],m)
        out,stats=execute(spec.transformations[0],m)
        assert stats.applied_matches_per_rule.get('MultiValuedProperty2Field',0)==int(upper>1)
        assert stats.applied_matches_per_rule.get('Property2Field',0)==(1 if label=='guard' and upper>1 else 2)
        owner,=out.get_traced_targets('Employee','ClassDeclaration')
        fields=out.get_traced_targets('departments','FieldDeclaration')
        assert set(fields)=={k for k in links(out,owner,'bodyDeclarations')
                             if out.nodes[k].class_name=='FieldDeclaration'}
        declarations=[]
        ranks=[]
        for f in fields:
            (t,)=links(out,f,'fieldType')
            attrs=out.nodes[t].attrs
            rank=attrs['arrayDimensions']
            name=out.nodes[f].attrs['name']
            assert attrs['isArray']==(rank>0) and attrs['name']=='Department' and name=='departments'
            ranks.append(rank)
            declarations.append(out.nodes[f].attrs['visibility']+' '+attrs['name']+'[]'*rank+' '+name+';')
        assert sorted(ranks)==expected
        if upper>1:
            assert sum(r==1 for r in ranks)==1
            assert (len(ranks)==1 and ranks[0]==1)==(label=='guard')
        # Project only these fields, ignoring constructors, imports and all other members.
        compile_java({'Employee.java':'class Department {} class Employee { '+
                      ' '.join(declarations)+' }'},expected=len(fields)==1)
        print(label,upper,sorted(ranks),'field projection', 'accepted' if len(fields)==1 else 'duplicate')
    # Enumerate four alternative targets for the same property of upper bound 2.
    for ranks in [[],[0],[1],[0,1]]:
        weak=bool(ranks)
        exists_array=1 in ranks
        exactly_one_array=sum(x==1 for x in ranks)==1
        strict=len(ranks)==1 and ranks[0]==1
        print('target',ranks,'typed, array, one array, strict:',weak,exists_array,exactly_one_array,strict)

def study_resolution():
    # A shared observation obtained by the Java compiler, independent of both mappings.
    observed={}
    for variant,header,typ in [('simple','import hr.Department;', 'Department'),
                               ('qualified','', 'hr.Department'),
                               ('redirect','import sales.Department;', 'Department')]:
        employee = header + ' class Employee { ' + typ + ''' home;
            public static void main(String[] args) throws Exception {
                System.out.print(Employee.class.getDeclaredField("home").getType().getName());
            }
        }'''
        observed[variant]=compile_java({
            'hr/Department.java':'package hr; public class Department {}',
            'sales/Department.java':'package sales; public class Department {}',
            'Employee.java':employee},run=True)
    assert list(observed.values())==['hr.Department','hr.Department','sales.Department']
    # Each transformation has its own pair of correspondence facts.
    mapped_uml_type='hr.Department'
    tables={'hr.Department':'hr_dept','sales.Department':'sales_dept'}
    matrix=[]
    for variant in ('simple','redirect'):
        for fk in ['hr_dept','sales_dept']:
            u_ok=observed[variant]==mapped_uml_type
            j_ok=tables[observed[variant]]==fk
            end_ok=tables[mapped_uml_type]==fk
            matrix.append((u_ok,j_ok,end_ok))
            print(variant,fk,'UML-Java, Java-schema, endpoints:',u_ok,j_ok,end_ok)
    assert matrix==[(True,True,True),(True,False,False),(False,False,True),(False,True,False)]
    print('Java declarations:',observed)
    # Compare each Java artifact against every fixed context. The first
    # requirement preserves UML type, the second checks a schema endpoint.
    def partition(style):
        groups={}
        for program, resolved in observed.items():
            verdicts=tuple((u==resolved, tables[resolved]==fk)
                           for u,fk in itertools.product(tables,tables.values()))
            if style:
                verdicts+=(program=='qualified',)
            groups.setdefault(verdicts,[]).append(program)
        return list(groups.values())
    assert partition(False)==[['simple','qualified'],['redirect']]
    assert partition(True)==[['simple'],['qualified'],['redirect']]
    print('Java classes of indistinguishable artifacts:',partition(False),partition(True))

def study_sql():
    # Test the policy "one FK in total for this role". In this fixture all FKs
    # originate in home_code. Excluding duplicates is a separate strengthening.
    for targets in [[],['department'],['employee'],['department','employee']]:
        with sqlite3.connect(':memory:') as db:
            db.execute('PRAGMA foreign_keys=ON')
            db.execute('CREATE TABLE department(code INTEGER PRIMARY KEY)')
            suffix=''.join(', FOREIGN KEY(home_code) REFERENCES '+t+'(code)' for t in targets)
            db.execute('CREATE TABLE employee(code INTEGER PRIMARY KEY,home_code INTEGER'+suffix+')')
            rows=db.execute('PRAGMA foreign_key_list(employee)').fetchall()
            assert sorted((r[2],r[3],r[4]) for r in rows)==sorted((t,'home_code','code') for t in targets)
            filtered=sum(r[2]=='department' for r in rows)==1
            strict=len(rows)==1 and filtered
            db.execute('INSERT INTO department VALUES(7)')
            try:
                db.execute('INSERT INTO employee VALUES(1,7)')
                accepted=True
            except sqlite3.IntegrityError as e:
                assert e.sqlite_errorname=='SQLITE_CONSTRAINT_FOREIGNKEY'
                accepted=False
            assert accepted==('employee' not in targets)
            assert strict==(targets==['department'])
            print('SQL',targets,'filtered, strict, insert:',filtered,strict,accepted)
