import DSLTrans.Slots

namespace DSLTrans
open Slots

/-- Candidate slots with a common creation site in the strict past.
The plan deliberately includes tuples that may fail a guard or a lookup. -/
def supported (plan : Plan) (b : Env) (k : Key) (x : Obj) : Bool :=
  (plan x.cls).contains (ticket x) && k.vars.all (fun i => x.origin.contains (b i))

theorem support_exact {g : Graph} {pool} (sub : g.nodes ⊆ pool)
    (past : Program) (p b k x) :
    Candidate (run g past) p g b k x ↔
    supported (planFor past pool g.cls) b k x = true ∧ Candidate (run g past) p g b k x := by
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have c := covers past sub x h.1
  simp only [supported, Bool.and_eq_true, List.contains_iff, List.all_eq_true]
  exact ⟨c,h.2.2.1⟩

theorem prune_reuse {g : Graph} {pool} (sub : g.nodes ⊆ pool) (past : Program) (r b) :
    Fires (run g past) r g b ↔ Hit r.pat g b ∧ ∀ k ∈ r.reads,
      Unique (fun x => supported (planFor past pool g.cls) b k x = true ∧
        Candidate (run g past) r.pat g b k x) := by
  have eq : ∀ k, Candidate (run g past) r.pat g b k =
      (fun x => supported (planFor past pool g.cls) b k x = true ∧
        Candidate (run g past) r.pat g b k x) :=
    fun k => funext (fun x => propext (support_exact sub past r.pat b k x))
  exact and_congr_right (fun _ => forall_congr' fun k =>
    forall_congr' fun _ => iff_of_eq (congrArg Unique (eq k)))

theorem no_site_no_fire {past g} {r : Rule} {b} {k : Key}
    (read : k ∈ r.reads) (well : ∀ i ∈ k.vars, i ∈ r.pat.vars)
    (empty : sites past r.pat k = []) : ¬ Fires (run g past) r g b := by
  intro h
  obtain ⟨_,c,_⟩ := h.2 k read
  obtain ⟨r,f,_,membership,_⟩ := candidate_site h.1 well c
  simp [empty] at membership

/-- Post domains may be intersected with these supports, but support
alone is insufficient evidence of firing. -/
def domain (plan : Plan) (q : Post) (b : Env) (i : Nat) (x : Obj) : Prop :=
  ticket x ∈ plan x.cls ∧ ∀ e ∈ q.traces, e.1 = i → b e.2 ∈ x.origin

theorem prune_post {o plan} (cover : CoversOutput plan o) (q : Post) (b : Env) :
    Witness o q b ↔
    ∃ w : Nat → Obj, (q.vars.map w).Nodup ∧
    (∀ i ∈ q.vars, domain plan q b i (w i) ∧ o.node (w i) ∧ (w i).cls ∈ q.types i) ∧
    (∀ e ∈ q.links, e.1 ∈ q.vars ∧ e.2.2 ∈ q.vars ∧ o.edge e.2.1 (w e.1) (w e.2.2)) ∧
    (∀ e ∈ q.traces, e.1 ∈ q.vars ∧ b e.2 ∈ (w e.1).origin) ∧
    q.guard ((q.vars.map w).map Obj.val) = true := by
  constructor
  · rintro ⟨w,nd,ns,es,tr,test⟩
    refine ⟨w,nd,?_,es,tr,test⟩
    intro i hi
    exact ⟨⟨cover _ (ns i hi).1,fun e he eq => by rw [← eq]; exact (tr e he).2⟩,ns i hi⟩
  · rintro ⟨w,nd,ns,rest⟩
    exact ⟨w,nd,fun i hi => (ns i hi).2,rest⟩

/-- The sparse index scans only rules that explicitly mention the label.
In particular, two reused endpoints cannot create a link on their own. -/
def edgeIndex (l : Layer) (n : Nat) :=
  l.filter fun r => r.edges.any fun e => e.rel == n

def sparseEdge (g : Graph) (n : Nat) (x y : Obj) : Program → Prop
  | [] => False
  | l :: past => sparseEdge g n x y past ∨
    ∃ r ∈ edgeIndex l n, ∃ b, Fires (run g past) r g b ∧
      ∃ e ∈ r.edges, e.rel = n ∧ Select (run g past) r g b e.src x ∧
        Select (run g past) r g b e.dst y

theorem sparse_exact (g t n x y) : (run g t).edge n x y ↔ sparseEdge g n x y t := by
  induction t with
  | nil => exact Iff.rfl
  | cons l past ih =>
    rw [sparseEdge, ← ih]
    apply or_congr_right
    constructor
    · rintro ⟨r,hr,b,fire,e,he,eq,rest⟩
      exact ⟨r,List.mem_filter.mpr ⟨hr,List.any_eq_true.mpr ⟨e,he,by simp [eq]⟩⟩,
        b,fire,e,he,eq,rest⟩
    · rintro ⟨r,hr,rest⟩
      exact ⟨r,(List.mem_filter.mp hr).1,rest⟩

def traceEvents (g : Graph) (src : Nat) (x : Obj) : Program → Prop
  | [] => False
  | l :: past => traceEvents g src x past ∨ ∃ r ∈ l, ∃ b, Fires (run g past) r g b ∧
      src ∈ r.pat.vars.map b ∧ ∃ f ∈ r.fresh, x = make r.pat g b f

theorem trace_exact (g t src x) :
    (run g t).node x ∧ src ∈ x.origin ↔ traceEvents g src x t := by
  induction t with
  | nil => exact ⟨fun h => h.1,False.elim⟩
  | cons l past ih =>
    rw [traceEvents, ← ih]
    constructor
    · rintro ⟨old|⟨r,hr,b,fire,f,hf,rfl⟩,m⟩
      · exact Or.inl ⟨old,m⟩
      · exact Or.inr ⟨r,hr,b,fire,m,f,hf,rfl⟩
    · rintro (⟨node,m⟩|⟨r,hr,b,fire,m,f,hf,rfl⟩)
      · exact ⟨Or.inl node,m⟩
      · exact ⟨Or.inr ⟨r,hr,b,fire,f,hf,rfl⟩,m⟩

/-- Exact closure on every relation. A proposed relation can be validated
lazily by rejecting unsupported positives, provided no producers are omitted. -/
theorem lazy_exact {α : Type} (facts : α → Prop) (producers : α → Prop)
    (required : ∀ i, producers i → facts i) :
    (∀ i, facts i → producers i) ↔ facts = producers := by
  refine ⟨fun checked => funext fun i => propext ⟨checked i, required i⟩, ?_⟩
  rintro rfl i
  exact id

end DSLTrans
