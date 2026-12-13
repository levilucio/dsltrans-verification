import DSLTrans.Semantics

/-! Structural postconditions only. Each component has its own variables.
Factoring the existential quantifiers must preserve global injectivity. -/
namespace DSLTrans.Factoring

structure Block where
  vars : List Nat
  links : List (Nat × Nat × Nat) := []
  traces : List (Nat × Nat) := []

def join (a b : Block) : Block :=
  ⟨a.vars ++ b.vars,a.links ++ b.links,a.traces ++ b.traces⟩

def post (ty : Nat → Types) (a : Block) : Post := ⟨a.vars,ty,a.links,a.traces,fun _ => true⟩

def localOK (a : Block) :=
  a.links.all (fun e => a.vars.contains e.1 && a.vars.contains e.2.2) &&
  a.traces.all (fun e => a.vars.contains e.1)

def splitOK (a b : Block) :=
  localOK a && localOK b && a.vars.all (fun i => !(b.vars.contains i))

def independent (ty : Nat → Types) (a b : Block) :=
  a.vars.all fun i => b.vars.all fun j => (ty i).all fun c => !(ty j).contains c

def Fits (o : Output) (ty : Nat → Types) (env : Env) (a : Block) (w : Nat → Obj) :=
  (a.vars.map w).Nodup ∧ (∀ i ∈ a.vars, o.node (w i) ∧ (w i).cls ∈ ty i) ∧
  (∀ e ∈ a.links, o.edge e.2.1 (w e.1) (w e.2.2)) ∧
  ∀ e ∈ a.traces, env e.2 ∈ (w e.1).origin

theorem fits_iff {a : Block} (ok : localOK a) (o ty env) :
    Witness o (post ty a) env ↔ ∃ w, Fits o ty env a w := by
  simp only [localOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff] at ok
  constructor
  · rintro ⟨w,nd,ns,es,tr,_⟩
    exact ⟨w,nd,ns,fun e he => (es e he).2.2,fun e he => (tr e he).2⟩
  · rintro ⟨w,nd,ns,es,tr⟩
    exact ⟨w,nd,ns,fun e he => ⟨(ok.1 e he).1,(ok.1 e he).2,es e he⟩,
      fun e he => ⟨ok.2 e he,tr e he⟩,rfl⟩

theorem transport {a o ty env u} {w : Nat → Obj} (ok : localOK a) (fit : Fits o ty env a u)
    (same : ∀ i ∈ a.vars, w i = u i) : Fits o ty env a w := by
  simp only [localOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff] at ok
  obtain ⟨nd,ns,es,tr⟩ := fit
  refine ⟨by rw [List.map_congr_left same]; exact nd,?_,?_,?_⟩
  · intro i hi; rw [same _ hi]; exact ns i hi
  · intro e he; rw [same _ (ok.1 e he).1,same _ (ok.1 e he).2]; exact es e he
  · intro e he; rw [same _ (ok.2 e he)]; exact tr e he

theorem joined {a b} (ok : splitOK a b) : localOK (join a b) := by
  simp only [splitOK,Bool.and_eq_true,localOK,List.all_eq_true,List.contains_iff] at ok
  simp only [localOK,join,Bool.and_eq_true,List.all_eq_true,List.contains_iff,List.mem_append]
  obtain ⟨⟨⟨left,lt⟩,⟨right,rt⟩⟩,_⟩ := ok
  constructor
  · rintro e (h|h)
    · exact ⟨Or.inl (left e h).1,Or.inl (left e h).2⟩
    · exact ⟨Or.inr (right e h).1,Or.inr (right e h).2⟩
  · rintro e (h|h)
    · exact Or.inl (lt e h)
    · exact Or.inr (rt e h)

theorem split_exact {a b} (ok : splitOK a b) (o ty env) :
    Witness o (post ty (join a b)) env ↔
    ∃ u v, Fits o ty env a u ∧ Fits o ty env b v ∧
      ∀ i ∈ a.vars, ∀ j ∈ b.vars, u i ≠ v j := by
  rw [fits_iff (joined ok)]
  simp [splitOK,
    List.contains_iff] at ok
  constructor
  · rintro ⟨w,nd,ns,es,tr⟩
    simp only [join,List.map_append,List.Nodup,List.pairwise_append,List.forall_mem_append] at *
    exact ⟨w,w,⟨nd.1,ns.1,es.1,tr.1⟩,⟨nd.2.1,ns.2,es.2,tr.2⟩,
      fun i hi j hj => nd.2.2 _ (List.mem_map_of_mem hi) _ (List.mem_map_of_mem hj)⟩
  · rintro ⟨u,v,fu,fv,ne⟩
    let w := fun i => if i ∈ a.vars then u i else v i
    have left : ∀ i ∈ a.vars, w i = u i := fun i h => if_pos h
    have right : ∀ i ∈ b.vars, w i = v i := fun i h => if_neg (fun m => ok.2 i m h)
    obtain ⟨da,na,ea,ta⟩ := transport ok.1.1 fu left
    obtain ⟨db,nb,eb,tb⟩ := transport ok.1.2 fv right
    refine ⟨w,?_⟩
    simp only [Fits,join,List.map_append,List.Nodup,List.pairwise_append,List.forall_mem_append]
    refine ⟨⟨da,db,?_⟩,⟨na,nb⟩,⟨ea,eb⟩,ta,tb⟩
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [left i hi,right j hj]
    exact ne i hi j hj

theorem factor_independent {a b ty} (ok : splitOK a b) (sep : independent ty a b) (o env) :
    Witness o (post ty (join a b)) env ↔
      Witness o (post ty a) env ∧ Witness o (post ty b) env := by
  rw [split_exact ok]
  simp only [splitOK,Bool.and_eq_true] at ok
  rw [fits_iff ok.1.1,fits_iff ok.1.2]
  constructor
  · rintro ⟨u,v,fu,fv,_⟩
    exact ⟨⟨u,fu⟩,v,fv⟩
  · rintro ⟨⟨u,fu⟩,v,fv⟩
    refine ⟨u,v,fu,fv,?_⟩
    intro i hi j hj eq
    simp [independent] at sep
    have cls := (fu.2.1 i hi).2
    rw [eq] at cls
    exact sep i hi j hj _ cls (fv.2.1 j hj).2

end DSLTrans.Factoring
