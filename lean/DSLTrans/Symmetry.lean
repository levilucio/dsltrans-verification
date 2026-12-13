import DSLTrans.Renaming
import DSLTrans.Cutoff

namespace DSLTrans
namespace Perm

def refl : Perm := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def thenDo (a b : Perm) : Perm :=
  ⟨b.f ∘ a.f, a.inv ∘ b.inv,
    fun x => by simp [b.left,a.left], fun x => by simp [a.right,b.right]⟩

def exchange (x y j : Nat) := if j = x then y else if j = y then x else j

theorem twice (x y i) : exchange x y (exchange x y i) = i := by
  by_cases a : i = x
  · subst i; by_cases b : y = x <;> simp [exchange,b]
  · by_cases b : i = y <;> simp [exchange,a,b]

def swap (x y : Nat) : Perm := ⟨exchange x y,exchange x y,twice x y,twice x y⟩

/-- Two ordered injections with equal slot colours extend to a permutation
of the entire universe preserving each colour. -/
theorem align (colour : Nat → Nat) {xs ys : List Nat}
    (a : xs.Nodup) (b : ys.Nodup) (agree : xs.map colour = ys.map colour) :
    ∃ π : Perm, xs.map π.f = ys ∧ ∀ z, colour (π.f z) = colour z := by
  induction xs generalizing ys with
  | nil =>
    simp at agree
    subst ys
    exact ⟨refl,rfl,fun _ => rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at agree
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at agree
      obtain ⟨nx,dx⟩ := List.nodup_cons.mp a
      obtain ⟨ny,dy⟩ := List.nodup_cons.mp b
      obtain ⟨π,map,fix⟩ := ih dx dy agree.2
      have fresh : π.f x ∉ ys := by rw [← map, mem]; exact nx
      refine ⟨π.thenDo (swap (π.f x) y), ?_, ?_⟩
      · change (x :: xs).map ((swap (π.f x) y).f ∘ π.f) = y :: ys
        rw [← List.map_map, List.map_cons, map, List.map_cons]
        congr 1
        · simp [swap,exchange]
        · suffices ys.map (swap (π.f x) y).f = ys.map id by simpa using this
          apply List.map_congr_left
          intro z hz
          have l : z ≠ π.f x := by intro e; subst z; contradiction
          have r : z ≠ y := by intro e; subst z; contradiction
          simp [swap,exchange,l,r]
      · intro z
        change colour (exchange (π.f x) y (π.f z)) = colour z
        rw [← fix z]
        unfold exchange
        split
        · rename_i h; rw [h,fix,agree.1]
        · split
          · rename_i h; rw [h,fix,agree.1]
          · rfl
end Perm

def BadMatch (s : Schema) (t : Program) (p : Pattern) (q : Post) (n : Nat)
    (g : Graph) (b : Env) := Valid s g ∧ g.nodes.length ≤ n ∧ Hit p g b ∧ ¬ Witness (run g t) q b

/-- Fixed type layout. Variable-length live lists move within the slot
universe. A layout can encode the pair (class, local index) as one Nat. -/
theorem typed_symmetry (s t p q n) (layout : Nat → Nat) (ys : List Nat) (nd : ys.Nodup) :
    (∃ g b, BadMatch s t p q n g b ∧ g.cls = layout ∧
      (p.vars.map b).map layout = ys.map layout) ↔
    (∃ g b, BadMatch s t p q n g b ∧ g.cls = layout ∧ p.vars.map b = ys) := by
  constructor
  · rintro ⟨g,b,⟨v,le,m,bad⟩,ty,shape⟩
    obtain ⟨π,map,fix⟩ := Perm.align layout m.inj nd shape
    refine ⟨π.graph g,π.f ∘ b,⟨π.valid v,by simpa [Perm.graph] using le,π.hit m,π.bad bad⟩,
      ?_,by simpa using map⟩
    funext x
    change g.cls (π.inv x) = layout x
    rw [ty, ← fix (π.inv x), π.right]
  · rintro ⟨g,b,bad,ty,eq⟩
    exact ⟨g,b,bad,ty,by rw [eq]⟩

/-- With freely transported types, the first |Pre| identifiers suffice.
This does not license testing a single match of a fixed concrete graph. -/
theorem canonical_bound (s t p q n) :
    Bounded s t p q n ↔
    ∀ g, Valid s g → g.nodes.length ≤ n → ∀ b, Hit p g b →
      p.vars.map b = List.range p.vars.length → Witness (run g t) q b := by
  constructor
  · exact fun h g v le b m _ => h g v le b m
  · intro test g v le b m
    apply Classical.byContradiction
    intro bad
    have same : (p.vars.map b).map (fun _ => 0) =
        (List.range p.vars.length).map (fun _ => 0) := by
      simp [Function.comp_def,List.map_const']
    obtain ⟨π,map,_⟩ := Perm.align _ m.inj List.nodup_range same
    exact π.bad bad (test _ (π.valid v) (by simpa [Perm.graph] using le)
      _ (π.hit m) (by simpa using map))

theorem cutoff_canonical {s t p depth n} (ok : certifiedBound s t p depth = some n) (q : Post) :
    Universal s t p q ↔
    ∀ g, Valid s g → g.nodes.length ≤ n → ∀ b, Hit p g b →
      p.vars.map b = List.range p.vars.length → Witness (run g t) q b :=
  (cutoff_correct ok q).trans (canonical_bound s t p q n)

end DSLTrans
