import DSLTrans.Semantics

/-! Equivariance of full execution. The permutation acts on the source,
including all attributes and relations, and on the binding part of target IDs. -/
namespace DSLTrans

theorem nodup_map {α β : Type} {xs : List α} (nd : xs.Nodup) {f : α → β}
    (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) nd

structure Perm where
  f : Nat → Nat
  inv : Nat → Nat
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x

namespace Perm
variable (π : Perm)

def symm : Perm := ⟨π.inv,π.f,π.right,π.left⟩
@[simp] theorem cancel (x) : π.symm.f (π.f x) = x := π.left x
@[simp] theorem cancel' (x) : π.f (π.symm.f x) = x := π.right x

theorem inj (x y) (eq : π.f x = π.f y) : x = y :=
  (π.left x).symm.trans ((congrArg π.inv eq).trans (π.left y))

@[simp] theorem mem {x : Nat} {xs : List Nat} : π.f x ∈ xs.map π.f ↔ x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    rw [← π.inj _ _ eq]; exact hy
  · exact List.mem_map_of_mem

def graph (g : Graph) : Graph :=
  ⟨g.nodes.map π.f, g.cls ∘ π.inv, g.val ∘ π.inv, fun r x y => g.edge r (π.inv x) (π.inv y)⟩

@[simp] theorem cls (g : Graph) (x) : (π.graph g).cls (π.f x) = g.cls x := by
  simp [graph, π.left]

@[simp] theorem edge (g : Graph) (r x y) :
    (π.graph g).edge r (π.f x) (π.f y) ↔ g.edge r x y := by simp [graph, π.left]

@[simp] theorem arc (g : Graph) (a : Arc) (x y) :
    a.has (π.graph g) (π.f x) (π.f y) ↔ a.has g x y := by
  unfold Arc.has; split <;> simp

@[simp] theorem back (g : Graph) : π.symm.graph (π.graph g) = g := by
  cases g
  simp [graph, symm, List.map_map, Function.comp_def, π.left]

theorem valid {g s} (v : Valid s g) : Valid s (π.graph g) := by
  have pull : ∀ x ∈ (π.graph g).nodes, π.inv x ∈ g.nodes := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [π.left]; exact hy
  have old : ∀ a x y, Arc.has a (π.graph g) x y → a.has g (π.inv x) (π.inv y) := by
    intro a x y; unfold Arc.has; split <;> exact id
  constructor
  · exact nodup_map v.distinct π.inj
  · exact fun x hx => v.typed _ (pull x hx)
  · exact fun x hx => v.data _ (pull x hx)
  · exact fun x hx y hy => v.links _ (pull x hx) _ (pull y hy)
  · intro a ha x hx y hy z hz h₁ h₂
    exact π.symm.inj _ _ (v.functional a ha _ (pull x hx) _ (pull y hy) _ (pull z hz)
      (old _ _ _ h₁) (old _ _ _ h₂))
  · intro x hx d hd
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [cls] at hd
    obtain ⟨ys,nd,len,sub,h⟩ := v.lower y hy d hd
    refine ⟨ys.map π.f,nodup_map nd π.inj,by simp [len],?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact List.mem_map_of_mem (sub hw)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      simpa using h w hw
  · intro x hx a n eq ys nd sub he
    have h := v.upper _ (pull x hx) a n eq (ys.map π.inv) (nodup_map nd π.symm.inj)
      (by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact pull y (sub hy))
      (by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact old _ _ _ (he y hy))
    simpa using h
  · intro x hx y hy z hz r q cr cq er eq
    have h := v.parent _ (pull x hx) _ (pull y hy) _ (pull z hz) r q cr cq er eq
    exact ⟨π.symm.inj _ _ h.1,h.2⟩
  · obtain ⟨ht,lt⟩ := v.forest
    exact ⟨ht ∘ π.inv,fun x hx y hy => lt _ (pull x hx) _ (pull y hy)⟩

def obj (x : Obj) := { x with origin := x.origin.map π.f }

@[simp] theorem undo (x) : π.symm.obj (π.obj x) = x := by
  simp [obj, List.map_map, Function.comp_def]

@[simp] theorem undo' (x) : π.obj (π.symm.obj x) = x := by
  simp [obj, List.map_map, Function.comp_def]

theorem obj_inj (x y) (eq : π.obj x = π.obj y) : x = y := by
  simpa using congrArg π.symm.obj eq

@[simp] theorem vals (p g b) : values p (π.graph g) (π.f ∘ b) = values p g b := by
  simp [values, graph, List.map_map, Function.comp_def, π.left]

theorem hit {p g b} (m : Hit p g b) : Hit p (π.graph g) (π.f ∘ b) := by
  refine ⟨by simpa using nodup_map m.inj π.inj, fun i h => List.mem_map_of_mem (m.live i h),
    fun i h => by simpa using m.typed i h, fun l h => by simpa using m.edge l h, by simpa using m.guard⟩

theorem made (p g b f) : make p (π.graph g) (π.f ∘ b) f = π.obj (make p g b f) := by
  simp [make,obj]

structure Maps (a c : Output) : Prop where
  node : ∀ x, a.node x → c.node (π.obj x)
  edge : ∀ r x y, a.edge r x y → c.edge r (π.obj x) (π.obj y)

theorem cand {a c p g b k x} (fwd : π.Maps a c) (h : Candidate a p g b k x) :
    Candidate c p (π.graph g) (π.f ∘ b) k (π.obj x) := by
  exact ⟨fwd.node _ h.1,h.2.1,fun i hi => List.mem_map_of_mem (h.2.2.1 i hi),
    by rw [vals]; exact h.2.2.2⟩

theorem fires {a c r g b} (fwd : π.Maps a c) (rev : π.symm.Maps c a) (h : Fires a r g b) :
    Fires c r (π.graph g) (π.f ∘ b) := by
  refine ⟨π.hit h.1,fun k hk => ?_⟩
  obtain ⟨x,hx,only⟩ := h.2 k hk
  refine ⟨_,π.cand fwd hx,fun y hy => ?_⟩
  have back : Candidate a r.pat g b k (π.symm.obj y) := by
    have t := π.symm.cand rev hy
    rw [π.back, show π.symm.f ∘ (π.f ∘ b) = b from funext (fun z => π.left (b z))] at t
    exact t
  simpa using congrArg π.obj (only _ back)

theorem selects {a c r g b ref x} (fwd : π.Maps a c) (h : Select a r g b ref x) :
    Select c r (π.graph g) (π.f ∘ b) ref (π.obj x) := by
  cases ref with
  | fresh f => exact ⟨h.1, by rw [h.2,made]⟩
  | reuse k => exact ⟨h.1,π.cand fwd h.2⟩

theorem layer {a c} (fwd : π.Maps a c) (rev : π.symm.Maps c a) (g l) :
    π.Maps (step a g l) (step c (π.graph g) l) := by
  constructor
  · intro x hx
    rcases hx with old|⟨r,hr,b,h,f,hf,rfl⟩
    · exact Or.inl (fwd.node _ old)
    · exact Or.inr ⟨r,hr,_,π.fires fwd rev h,f,hf,(π.made _ _ _ _).symm⟩
  · intro n x y hx
    rcases hx with old|⟨r,hr,b,h,e,he,eq,sx,sy⟩
    · exact Or.inl (fwd.edge _ _ _ old)
    · exact Or.inr ⟨r,hr,_,π.fires fwd rev h,e,he,eq,π.selects fwd sx,π.selects fwd sy⟩

theorem execution (g t) :
    π.Maps (run g t) (run (π.graph g) t) ∧ π.symm.Maps (run (π.graph g) t) (run g t) := by
  induction t with
  | nil => exact ⟨⟨fun _ => id,fun _ _ _ => id⟩,⟨fun _ => id,fun _ _ _ => id⟩⟩
  | cons l t ih =>
    refine ⟨π.layer ih.1 ih.2 g l, ?_⟩
    have rev := π.symm.layer ih.2 ih.1 (π.graph g) l
    rw [π.back] at rev
    exact rev

theorem witness {a c q b} (fwd : π.Maps a c) (h : Witness a q b) :
    Witness c q (π.f ∘ b) := by
  obtain ⟨w,nd,ns,es,tr,guard⟩ := h
  refine ⟨π.obj ∘ w,by simpa using nodup_map nd π.obj_inj,?_,?_,?_,?_⟩
  · exact fun i hi => ⟨fwd.node _ (ns i hi).1,(ns i hi).2⟩
  · exact fun i hi => ⟨(es i hi).1,(es i hi).2.1,fwd.edge _ _ _ (es i hi).2.2⟩
  · exact fun i hi => ⟨(tr i hi).1,List.mem_map_of_mem (tr i hi).2⟩
  · simpa [List.map_map,Function.comp_def,obj] using guard

theorem bad {g t q b} (h : ¬ Witness (run g t) q b) :
    ¬ Witness (run (π.graph g) t) q (π.f ∘ b) := by
  intro w
  have back := π.symm.witness (π.execution g t).2 w
  rw [show π.symm.f ∘ (π.f ∘ b) = b from funext (fun z => π.left (b z))] at back
  exact h back

end Perm
end DSLTrans
