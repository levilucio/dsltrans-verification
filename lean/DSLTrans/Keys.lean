import DSLTrans.Semantics

/-! Executable producer analysis. It always ranges over the original strict
past, even when a projection drops some of its rules. -/
namespace DSLTrans

def options (p : Pattern) (types : Types) :=
  p.vars.filter fun j => (p.types j).any fun c => types.contains c

def possible (p : Pattern) (k : Key) (rf : Rule × Site) :=
  k.types.contains rf.2.cls &&
    k.vars.all (fun i => !(options rf.1.pat (p.types i)).isEmpty)

def sites (t : Program) (p : Pattern) (k : Key) :=
  (t.flatten.flatMap (fun r => r.fresh.map (fun f => (r,f)))).filter (possible p k)

def seeds (p : Pattern) (k : Key) (r : Rule) :=
  k.vars.flatMap fun i =>
    match options r.pat (p.types i) with
    | [j] => [j]
    | _ => []

def Arc.flip (a : Arc) : Arc := ⟨a.rel, !a.rev⟩

theorem Arc.flip_has {a : Arc} {g x y} (h : a.has g x y) : a.flip.has g y x := by
  cases a with | mk r rev => cases rev <;> simpa [flip, has] using h

def expand (s : Schema) (p : Pattern) (known : List Nat) :=
  known ++ p.links.flatMap fun l =>
    (if s.functional.contains l.arc && known.contains l.src then [l.dst] else []) ++
    (if s.functional.contains l.arc.flip && known.contains l.dst then [l.src] else [])

def close (s : Schema) (p : Pattern) (start : List Nat) : Nat → List Nat
  | 0 => start
  | n+1 => expand s p (close s p start n)

def determined (s : Schema) (p : Pattern) (k : Key) (r : Rule) :=
  let fixed := close s r.pat (seeds p k r) r.pat.vars.length
  r.pat.vars.all (fun i => fixed.contains i)

def unary (r : Rule) :=
  r.pat.vars.length == 1 && r.pat.links.isEmpty && r.reads.isEmpty

def byKey (s : Schema) (p : Pattern) (k : Key) : List (Rule × Site) → Bool
  | [(r,_)] => determined s p k r
  | _ => false

def checkKey (s : Schema) (t : Program) (p : Pattern) (k : Key) :=
  let ps := sites t p k
  (!k.vars.isEmpty && k.vars.all (fun i => p.vars.contains i)) &&
    (byKey s p k ps || ps.all (fun rf => unary rf.1))

def checkRule (s : Schema) (t : Program) (r : Rule) :=
  r.reads.all (checkKey s t r.pat)

def checkProgram (s : Schema) : Program → Bool
  | [] => true
  | l :: t => l.all (checkRule s t) && checkProgram s t

def project (s : Schema) : Program → Program
  | [] => []
  | l :: t => l.filter (checkRule s t) :: project s t

theorem project_sub (s : Schema) (t : Program) : (project s t).flatten ⊆ t.flatten := by
  induction t with
  | nil => simp [project]
  | cons l t ih =>
    intro r hr
    simp only [project, List.flatten_cons, List.mem_append, List.mem_filter] at *
    exact hr.elim (fun h => Or.inl h.1) (fun h => Or.inr (ih h))

theorem project_free {s} {t : Program} {r : Rule} (hr : r ∈ t.flatten) (free : r.reads = []) :
    r ∈ (project s t).flatten := by
  induction t with
  | nil => simp at hr
  | cons l t ih =>
    simp only [List.flatten_cons, List.mem_append] at hr
    rcases hr with a|a
    · simp [project, a, checkRule, free]
    · simp [project, ih a]

theorem project_id {s t} (ok : checkProgram s t) : project s t = t := by
  induction t with
  | nil => rfl
  | cons l t ih =>
    rw [checkProgram, Bool.and_eq_true] at ok
    rw [project, ih ok.2, List.filter_eq_self.mpr (List.all_eq_true.mp ok.1)]

/-- A competitor with the required Cartesian traces determines an actual
compatible column for each key. -/
structure Binds (g : Graph) (p : Pattern) (b : Env) (k : Key) (r : Rule) (u : Env) : Prop where
  hit : Hit r.pat g u
  keyed : ∀ i ∈ k.vars, ∃ j ∈ options r.pat (p.types i), u j = b i

theorem candidate_site {g t p b} {k : Key} {x} (m : Hit p g b)
    (well : ∀ i ∈ k.vars, i ∈ p.vars) (c : Candidate (run g t) p g b k x) :
    ∃ r f u, (r,f) ∈ sites t p k ∧ Binds g p b k r u ∧ x = make r.pat g u f := by
  obtain ⟨r, hr, u, hit, f, hf, rfl⟩ := origin c.1
  have binds : Binds g p b k r u := by
    refine ⟨hit, ?_⟩
    intro i hi
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (show b i ∈ r.pat.vars.map u from c.2.2.1 i hi)
    refine ⟨j, List.mem_filter.mpr ⟨hj, List.any_eq_true.mpr ⟨g.cls (u j), hit.typed j hj, ?_⟩⟩, e⟩
    simpa [e] using m.typed i (well i hi)
  refine ⟨r,f,u,List.mem_filter.mpr ⟨?_, ?_⟩, binds, rfl⟩
  · exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
  · rw [possible, Bool.and_eq_true]
    refine  ⟨?_, List.all_eq_true.mpr ?_⟩
    · simpa using (show f.cls ∈ k.types from c.2.1)
    · intro i hi
      obtain ⟨j,hj,_⟩ := binds.keyed i hi
      cases h : options r.pat (p.types i) <;> simp [h] at hj ⊢

theorem determined_unique {s g p b k r u v} (valid : Valid s g)
    (a : Binds g p b k r u) (d : Binds g p b k r v) (ok : determined s p k r) :
    r.pat.vars.map u = r.pat.vars.map v := by
  have fixed : ∀ n, ∀ j ∈ close s r.pat (seeds p k r) n, u j = v j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
      obtain ⟨x,hx,ex⟩ := a.keyed i hi
      obtain ⟨y,hy,ey⟩ := d.keyed i hi
      split at hj
      · rename_i z hz
        simp [hz] at hx hy hj
        subst x; subst y; subst j
        exact ex.trans ey.symm
      · contradiction
    | succ n ih =>
      intro j hj
      rw [close, expand] at hj
      rcases List.mem_append.mp hj with h|h
      · exact ih j h
      obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
      obtain ⟨hs,hd,ea⟩ := a.hit.edge l hl
      have ed := (d.hit.edge l hl).2.2
      rcases List.mem_append.mp h with h|h
      · split at h
        · rename_i cond
          simp at h cond
          subst j
          rw [← ih _ cond.2] at ed
          exact valid.functional _ cond.1 _ (a.hit.live _ hs) _ (a.hit.live _ hd)
            _ (d.hit.live _ hd) ea ed
        · contradiction
      · split at h
        · rename_i cond
          simp at h cond
          subst j
          rw [← ih _ cond.2] at ed
          exact valid.functional _ cond.1 _ (a.hit.live _ hd) _ (a.hit.live _ hs)
            _ (d.hit.live _ hs) (Arc.flip_has ea) (Arc.flip_has ed)
        · contradiction
  apply List.map_congr_left
  intro i hi
  exact fixed _ i (by simpa using List.all_eq_true.mp ok i hi)

end DSLTrans
