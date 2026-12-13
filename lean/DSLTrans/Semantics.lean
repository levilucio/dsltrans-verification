import DSLTrans.Graph

/-! A rule is interpreted once per injective match. A creation site number
names a rule and fresh apply variable together. The target carries its
immutable type, payload and Cartesian trace origins. All backward reads see
the preceding layer snapshot. No rule inspects object IDs. -/
namespace DSLTrans

structure Obj where
  site : Nat
  origin : List Nat
  cls : Nat
  val : Nat
  deriving DecidableEq, Repr

structure Site where
  id : Nat
  cls : Nat
  value : List Nat → Nat := fun _ => 0

structure Key where
  vars : List Nat
  types : Types
  compatible : List Nat → Nat → Bool := fun _ _ => true

inductive Ref where
  | fresh (site : Site)
  | reuse (read : Key)

structure EdgeSpec where
  src : Ref
  rel : Nat
  dst : Ref

structure Rule where
  pat : Pattern
  reads : List Key := []
  fresh : List Site := []
  edges : List EdgeSpec := []

abbrev Layer := List Rule
/-- Latest layer first, so that the tail is the entire strict past. -/
abbrev Program := List Layer

structure Output where
  node : Obj → Prop
  edge : Nat → Obj → Obj → Prop

structure Grows (a b : Output) : Prop where
  node : ∀ {x}, a.node x → b.node x
  edge : ∀ {r x y}, a.edge r x y → b.edge r x y

def make (p : Pattern) (g : Graph) (b : Env) (f : Site) : Obj :=
  ⟨f.id, p.vars.map b, f.cls, f.value (values p g b)⟩

def Candidate (a : Output) (p : Pattern) (g : Graph) (b : Env) (k : Key) (x : Obj) :=
  a.node x ∧ x.cls ∈ k.types ∧ (∀ i ∈ k.vars, b i ∈ x.origin) ∧
  k.compatible (values p g b) x.val = true

def Unique (P : Obj → Prop) := ∃ x, P x ∧ ∀ y, P y → y = x

def Fires (a : Output) (r : Rule) (g : Graph) (b : Env) :=
  Hit r.pat g b ∧ ∀ k ∈ r.reads, Unique (Candidate a r.pat g b k)

def Select (a : Output) (r : Rule) (g : Graph) (b : Env) : Ref → Obj → Prop
  | .fresh f, x => f ∈ r.fresh ∧ x = make r.pat g b f
  | .reuse k, x => k ∈ r.reads ∧ Candidate a r.pat g b k x

def step (a : Output) (g : Graph) (l : Layer) : Output where
  node x := a.node x ∨ ∃ r ∈ l, ∃ b, Fires a r g b ∧
    ∃ f ∈ r.fresh, x = make r.pat g b f
  edge n x y := a.edge n x y ∨ ∃ r ∈ l, ∃ b, Fires a r g b ∧ ∃ e ∈ r.edges,
    e.rel = n ∧ Select a r g b e.src x ∧ Select a r g b e.dst y

def run (g : Graph) : Program → Output
  | [] => ⟨fun _ => False, fun _ _ _ => False⟩
  | l :: t => step (run g t) g l

/-- A live object always has a producing hit. Dropping its backward conditions
here yields a safe overapproximation for the competitor analysis. -/
theorem origin {t g x} (hx : (run g t).node x) :
    ∃ r ∈ t.flatten, ∃ b, Hit r.pat g b ∧ ∃ f ∈ r.fresh, x = make r.pat g b f := by
  induction t with
  | nil => exact False.elim hx
  | cons l t ih =>
    rcases hx with old|⟨r, hr, b, fire, rest⟩
    · obtain ⟨r, hr, h⟩ := ih old
      exact ⟨r, by simp [hr], h⟩
    · exact ⟨r, by simp [hr], b, fire.1, rest⟩

theorem emit_free {t : Program} {r : Rule} {g b f}
    (hr : r ∈ t.flatten) (hm : Hit r.pat g b) (free : r.reads = [])
    (hf : f ∈ r.fresh) : (run g t).node (make r.pat g b f) := by
  induction t with
  | nil => simp at hr
  | cons l t ih =>
    simp only [List.flatten_cons, List.mem_append] at hr
    rcases hr with a|a
    · exact Or.inr ⟨r,a,b,⟨hm, by simp [free]⟩,f,hf,rfl⟩
    · exact Or.inl (ih a)

structure Post where
  vars : List Nat
  types : Nat → Types
  links : List (Nat × Nat × Nat) := []
  traces : List (Nat × Nat) := []
  guard : List Nat → Bool := fun _ => true

def Witness (o : Output) (q : Post) (b : Env) :=
  ∃ w : Nat → Obj, (q.vars.map w).Nodup ∧
    (∀ i ∈ q.vars, o.node (w i) ∧ (w i).cls ∈ q.types i) ∧
    (∀ e ∈ q.links, e.1 ∈ q.vars ∧ e.2.2 ∈ q.vars ∧ o.edge e.2.1 (w e.1) (w e.2.2)) ∧
    (∀ e ∈ q.traces, e.1 ∈ q.vars ∧ b e.2 ∈ (w e.1).origin) ∧
    q.guard ((q.vars.map w).map Obj.val) = true

theorem Witness.up {a c q b} (w : Witness a q b) (e : Grows a c) : Witness c q b := by
  obtain ⟨f, nd, ns, es, rest⟩ := w
  exact ⟨f, nd, fun i h => ⟨e.node (ns i h).1, (ns i h).2⟩,
    fun i h => ⟨(es i h).1, (es i h).2.1, e.edge (es i h).2.2⟩, rest⟩

def Holds (t : Program) (g : Graph) (p : Pattern) (q : Post) :=
  ∀ b, Hit p g b → Witness (run g t) q b

end DSLTrans
