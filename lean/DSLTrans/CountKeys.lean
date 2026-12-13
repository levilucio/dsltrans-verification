import DSLTrans.Counting

/-! Avoid materializing k+1 copies when the traces alone bound the number
of distinct qualifying objects. This test needs neither stability of the
other rules nor a global bound on the number of source objects. -/
namespace DSLTrans.Counting

def rootKey (q : Post) (root : Nat) : Key :=
  { types := q.types root
    vars := (q.traces.filter fun e => e.1 == root).map Prod.snd }

theorem root_candidate {t g} {p : Pattern} {b} {q : Post} {root x}
    (hr : root ∈ q.vars) (hit : ∃ w, Match (run g t) q b w ∧ w root = x) :
    Candidate (run g t) p g b (rootKey q root) x := by
  obtain ⟨w,ok,rfl⟩ := hit
  refine ⟨(ok.2.1 _ hr).1,(ok.2.1 _ hr).2,?_,rfl⟩
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  obtain ⟨mem,eq⟩ := List.mem_filter.mp he
  have same : e.1 = root := by simpa using eq
  rw [← same]
  exact (ok.2.2.2.1 e mem).2

def capOK (s : Schema) (t : Program) (p : Pattern) (q : Post) (root n : Nat) : Bool :=
  let k := rootKey q root
  let ps := sites t p k
  k.vars.all (fun i => p.vars.contains i) &&
    ps.all (fun rf => determined s p k rf.1) && decide (ps.length ≤ n)

theorem site_bound {s t g p b q root n} (v : Valid s g) (m : Hit p g b)
    (ok : capOK s t p q root n) : ¬ AtLeast (run g t) q b root (n+1) := by
  classical
  let k := rootKey q root
  let ps := sites t p k
  simp only [capOK,Bool.and_eq_true,List.all_eq_true,List.contains_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨well,det⟩,le⟩ := ok
  rintro ⟨xs,len,nd,each⟩
  let fromSite := fun rf : Rule × Site => ∃ u, Binds g p b k rf.1 u
  let pick := fun rf : Rule × Site =>
    if h : fromSite rf then make rf.1.pat g h.choose rf.2 else Obj.mk 0 [] 0 0
  have sub : xs ⊆ ps.map pick := by
    intro x hx
    obtain ⟨hr,hit⟩ := each x hx
    obtain ⟨r,f,u,site,binding,rfl⟩ := candidate_site m well (root_candidate hr hit)
    have ex : fromSite (r,f) := ⟨u,binding⟩
    refine List.mem_map.mpr ⟨(r,f),site,?_⟩
    have same := determined_unique v ex.choose_spec binding (det (r,f) site)
    simp only [pick,dif_pos ex,make,values,same]
  have bound := size_subset nd sub
  rw [len,List.length_map] at bound
  exact Nat.not_succ_le_self n (Nat.le_trans bound le)

end DSLTrans.Counting
