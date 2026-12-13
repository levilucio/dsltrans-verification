import DSLTrans.Cutoff

/-! A sequent for one positive match. An open lower multiplicity can be
split on an existing vertex or a new vertex. A failed search is never a proof. -/
namespace DSLTrans
namespace Certificates

def relation (a : Arc) (x y r u v : Nat) :=
  a.rel = r ∧ if a.rev then x = v ∧ y = u else x = u ∧ y = v

def seed (p : Pattern) (b : Env) (cls val : Env) : Graph :=
  ⟨p.vars.map b,cls,val,fun r u v =>
    ∃ l ∈ p.links, relation l.arc (b l.src) (b l.dst) r u v⟩

def add (h : Graph) (a : Arc) (x y : Nat) : Graph :=
  {h with nodes := if y ∈ h.nodes then h.nodes else y :: h.nodes
          edge := fun r u v => h.edge r u v ∨ relation a x y r u v}

private theorem from_rel {a x y r u v g} (e : Arc.has a g x y)
    (h : relation a x y r u v) : g.edge r u v := by
  obtain ⟨rfl,h⟩ := h
  unfold Arc.has at e
  split at h <;> simp_all

private theorem to_rel {g : Graph} {a x y}
    (h : ∀ r u v, relation a x y r u v → g.edge r u v) : a.has g x y := by
  unfold Arc.has
  split <;> apply h <;> simp_all [relation]

private theorem arcs {h g : Graph} (inc : ∀ r x y, h.edge r x y → g.edge r x y)
    (a : Arc) (x y) : a.has h x y → a.has g x y := by
  unfold Arc.has
  split <;> apply inc

theorem seed_sub {p g b} (m : Hit p g b) : Sub (seed p b g.cls g.val) g := by
  refine ⟨?_,rfl,rfl,arcs ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact m.live i hi
  · rintro r u v ⟨l,hl,e⟩
    exact from_rel (m.edge l hl).2.2 e

theorem seed_hit {p g b} (m : Hit p g b) : Hit p (seed p b g.cls g.val) b := by
  refine ⟨m.inj,fun _ hi => List.mem_map_of_mem hi,m.typed,?_,m.guard⟩
  intro l hl
  obtain ⟨hs,hd,_⟩ := m.edge l hl
  exact ⟨hs,hd,to_rel (fun _ _ _ e => ⟨l,hl,e⟩)⟩

/-- Nodes are either aliased to an existing one or newly introduced. -/
theorem add_sub {h g a x y} (e : Sub h g) (live : y ∈ g.nodes) (edge : Arc.has a g x y) :
    Sub (add h a x y) g := by
  refine ⟨?_,e.cls,e.val,arcs ?_⟩
  · intro z hz
    simp only [add] at hz
    split at hz
    · exact e.live hz
    · rcases List.mem_cons.mp hz with rfl|m
      · exact live
      · exact e.live m
  · rintro r u v (old|new)
    · exact e.link ⟨r,false⟩ u v old
    · exact from_rel edge new

theorem missing {s h g x d} (v : Valid s g) (e : Sub h g) (live : x ∈ h.nodes)
    (need : d ∈ s.need (h.cls x)) (gap : ¬ Supply h x d h.nodes) :
    ∃ y ∈ g.nodes, h.cls y ∈ d.types ∧ d.arc.has g x y ∧
      ¬ (y ∈ h.nodes ∧ d.arc.has h x y) := by
  rw [e.cls] at need ⊢
  obtain ⟨ys,nd,len,sub,links⟩ := v.lower x (e.live live) d need
  apply Classical.byContradiction
  intro none
  have kept : ∀ y ∈ ys, y ∈ h.nodes ∧ d.arc.has h x y := by
    intro y hy
    exact Classical.byContradiction fun no =>
      none ⟨y,sub hy,(links y hy).1,(links y hy).2,no⟩
  exact gap ⟨ys,nd,len,fun y hy => (kept y hy).1,fun y hy => ⟨by rw [e.cls]; exact (links y hy).1,(kept y hy).2⟩⟩

/-- Local hereditary failures can discharge infeasible partial graphs.
Both split branches are universally quantified. The fresh name and its
attribute values are arbitrary. No finite resource limit is a constructor. -/
inductive Proof (s : Schema) (t : Program) (q : Post) (b : Env) : Graph → Prop where
  | witness {h} (pass : Witness (run h (project s t)) q b) : Proof s t q b h
  | impossible {h} (invalid : ∀ g, Valid s g → Sub h g → False) : Proof s t q b h
  | split {h : Graph} {x d} (live : x ∈ h.nodes) (need : d ∈ s.need (h.cls x))
      (gap : ¬ Supply h x d h.nodes)
      (alias : ∀ y ∈ h.nodes, h.cls y ∈ d.types → ¬ d.arc.has h x y →
        Proof s t q b (add h d.arc x y))
      (fresh : ∀ y, y ∉ h.nodes → h.cls y ∈ d.types → s.allowed (h.cls y) (h.val y) →
        Proof s t q b (add h d.arc x y)) : Proof s t q b h

theorem proof_sound {s t q b h g} (cert : Proof s t q b h) (v : Valid s g) (e : Sub h g) :
    Witness (run g t) q b := by
  induction cert with
  | witness pass => exact pass.up (projection v e t)
  | impossible invalid => exact False.elim (invalid g v e)
  | @split h x d live need gap _ _ ia iff =>
    obtain ⟨y,hy,ty,edge,missingEdge⟩ := missing v e live need gap
    have inc := add_sub e hy edge
    by_cases old : y ∈ h.nodes
    · exact ia y old ty (fun edge => missingEdge ⟨old,edge⟩) inc
    · have data : s.allowed (h.cls y) (h.val y) := by rw [e.cls,e.val]; exact v.data y hy
      exact iff y old ty data inc

/-- All typed, valued minimal seeds suffice, including when a whole-program
cutoff cannot be certified. The proof does not assume the conclusion for a
concrete extension, only derivations for these initial graphs. -/
theorem all_seeds {s t p q}
    (certs : ∀ cls val b, Hit p (seed p b cls val) b →
      Proof s t q b (seed p b cls val)) : Universal s t p q := by
  intro g v b m
  exact proof_sound (certs _ _ _ (seed_hit m)) v (seed_sub m)

end Certificates
end DSLTrans
