import Std

/-! Exact classes and local data are natural-number codes. A type is a list of
allowed concrete classes. Edges are observed only between live vertices. -/
namespace DSLTrans

abbrev Types := List Nat
abbrev Env := Nat → Nat

structure Graph where
  nodes : List Nat
  cls : Nat → Nat
  val : Nat → Nat
  edge : Nat → Nat → Nat → Prop

structure Arc where
  rel : Nat
  rev : Bool := false
  deriving DecidableEq, Repr

def Arc.has (a : Arc) (g : Graph) (x y : Nat) :=
  if a.rev then g.edge a.rel y x else g.edge a.rel x y

structure Demand where
  arc : Arc
  lower : Nat
  types : Types

structure Schema where
  classes : Types
  need : Nat → List Demand
  allowed : Nat → Nat → Prop := fun _ _ => True
  functional : List Arc := []
  upper : Arc → Option Nat := fun _ => none
  typed : Nat → Nat → Nat → Prop := fun _ _ _ => True
  contains : Nat → Bool := fun _ => false

def Supply (g : Graph) (x : Nat) (d : Demand) (ns : List Nat) : Prop :=
  ∃ ys : List Nat, ys.Nodup ∧ ys.length = d.lower ∧ ys ⊆ ns ∧
    ∀ y ∈ ys, g.cls y ∈ d.types ∧ d.arc.has g x y

def Functional (s : Schema) (g : Graph) : Prop :=
  ∀ a ∈ s.functional, ∀ x ∈ g.nodes, ∀ y ∈ g.nodes, ∀ z ∈ g.nodes,
    a.has g x y → a.has g x z → y = z

structure Valid (s : Schema) (g : Graph) : Prop where
  distinct : g.nodes.Nodup
  typed : ∀ x ∈ g.nodes, g.cls x ∈ s.classes
  data : ∀ x ∈ g.nodes, s.allowed (g.cls x) (g.val x)
  links : ∀ x ∈ g.nodes, ∀ y ∈ g.nodes, ∀ r, g.edge r x y → s.typed r (g.cls x) (g.cls y)
  functional : Functional s g
  lower : ∀ x ∈ g.nodes, ∀ d ∈ s.need (g.cls x), Supply g x d g.nodes
  upper : ∀ x ∈ g.nodes, ∀ a n, s.upper a = some n →
    ∀ ys : List Nat, ys.Nodup → ys ⊆ g.nodes → (∀ y ∈ ys, a.has g x y) → ys.length ≤ n
  parent : ∀ x ∈ g.nodes, ∀ y ∈ g.nodes, ∀ z ∈ g.nodes, ∀ r q,
    s.contains r → s.contains q → g.edge r x z → g.edge q y z → x = y ∧ r = q
  forest : ∃ height : Nat → Nat, ∀ x ∈ g.nodes, ∀ y ∈ g.nodes, ∀ r,
    s.contains r → g.edge r x y → height x < height y

/-- Literal inclusions suffice for induced restrictions. Inactive data can
always be chosen from the larger graph. Non-induced partial graphs may omit edges. -/
structure Sub (g h : Graph) : Prop where
  live : g.nodes ⊆ h.nodes
  cls : g.cls = h.cls
  val : g.val = h.val
  link : ∀ a : Arc, ∀ x y, a.has g x y → a.has h x y

theorem size_subset {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub (by simp)
    have h := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by intro e; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

def Closed (s : Schema) (g : Graph) (bag : List Nat) : Prop :=
  ∀ x ∈ bag, x ∈ g.nodes ∧ ∀ d ∈ s.need (g.cls x), Supply g x d bag

theorem Supply.weaken {g x d ns ns'} (h : Supply g x d ns) (sub : ns ⊆ ns') :
    Supply g x d ns' := by
  obtain ⟨ys, nd, len, sub', ha⟩ := h
  exact ⟨ys, nd, len, fun _ m => sub (sub' m), ha⟩

theorem Closed.join {s g xs ys} (a : Closed s g xs) (b : Closed s g ys) :
    Closed s g (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with l|r
  · exact ⟨(a x l).1, fun d hd => ((a x l).2 d hd).weaken (by simp)⟩
  · exact ⟨(b x r).1, fun d hd => ((b x r).2 d hd).weaken (by simp)⟩

theorem restrict_valid {s g bag} (v : Valid s g) (c : Closed s g bag) :
    ∃ h, Valid s h ∧ Sub h g ∧ Sub {g with nodes := h.nodes} h ∧ bag ⊆ h.nodes ∧ h.nodes.length ≤ bag.length := by
  let ns := g.nodes.filter (fun x => decide (x ∈ bag))
  have sub : ns ⊆ g.nodes := fun _ hx => (List.mem_filter.mp hx).1
  have keep : bag ⊆ ns := fun x hx => List.mem_filter.mpr ⟨(c x hx).1, decide_eq_true hx⟩
  have back : ns ⊆ bag := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have nd : ns.Nodup := v.distinct.sublist List.filter_sublist
  refine ⟨{g with nodes := ns}, ?_, ⟨sub, rfl, rfl, fun _ _ _ h => h⟩, ⟨fun _ a => a, rfl, rfl, fun _ _ _ a => a⟩, keep, size_subset nd back⟩
  obtain ⟨ht, ht'⟩ := v.forest
  exact ⟨nd, fun x a => v.typed x (sub a), fun x a => v.data x (sub a),
    fun x a y b => v.links x (sub a) y (sub b),
    fun l f x a y b z e => v.functional l f x (sub a) y (sub b) z (sub e),
    fun x a d m => ((c x (back a)).2 d m).weaken keep,
    fun x a l n e ys hy sy => v.upper x (sub a) l n e ys hy (fun _ m => sub (sy m)),
    fun x a y b z e => v.parent x (sub a) y (sub b) z (sub e),
    ht, fun x a y b => ht' x (sub a) y (sub b)⟩

structure Link where
  src : Nat
  dst : Nat
  arc : Arc

structure Pattern where
  vars : List Nat
  types : Nat → Types
  links : List Link := []
  guard : List Nat → Bool := fun _ => true

def values (p : Pattern) (g : Graph) (b : Env) := (p.vars.map b).map g.val

structure Hit (p : Pattern) (g : Graph) (b : Env) : Prop where
  inj : (p.vars.map b).Nodup
  live : ∀ i ∈ p.vars, b i ∈ g.nodes
  typed : ∀ i ∈ p.vars, g.cls (b i) ∈ p.types i
  edge : ∀ l ∈ p.links, l.src ∈ p.vars ∧ l.dst ∈ p.vars ∧ l.arc.has g (b l.src) (b l.dst)
  guard : p.guard (values p g b) = true

theorem Hit.up {p g h b} (m : Hit p g b) (e : Sub g h) : Hit p h b := by
  refine ⟨m.inj, fun i a => e.live (m.live i a), ?_, ?_, ?_⟩
  · rw [← e.cls]; exact m.typed
  · intro l hl
    obtain ⟨a,b',c⟩ := m.edge l hl
    exact ⟨a,b', e.link _ _ _ c⟩
  · unfold values; rw [← e.val]; exact m.guard

theorem Hit.down {p g h b} (m : Hit p g b) (e : Sub h g)
    (links : ∀ a : Arc, ∀ x y, a.has g x y → a.has h x y)
    (keep : p.vars.map b ⊆ h.nodes) : Hit p h b := by
  refine ⟨m.inj, fun i a => keep (List.mem_map.mpr ⟨i,a,rfl⟩), ?_, ?_, ?_⟩
  · rw [e.cls]; exact m.typed
  · intro l hl
    obtain ⟨a,b',c⟩ := m.edge l hl
    exact ⟨a,b', links _ _ _ c⟩
  · unfold values; rw [e.val]; exact m.guard

end DSLTrans
