import DSLTrans.Cutoff

/-! The two-layer counterexample, expressed in the same execution semantics as
the positive theorem. A and B have codes 0 and 1. Y is 0 and Xᵢ is i+1. -/
namespace DSLTrans.Example

def schema : Schema := { classes := [0,1], need := fun _ => [] }
def one : Pattern := { vars := [0], types := fun _ => [0] }
def pair (i : Nat) : Pattern :=
  { vars := [0,1], types := fun j => [j], guard := fun vs => vs[1]? == some i }
def base (i : Nat) : Rule := { pat := one, fresh := [⟨3*i,i+1,fun _ => 0⟩] }
def extra (i : Nat) : Rule := { pat := pair i, fresh := [⟨3*i+1,i+1,fun _ => 0⟩] }
def key (i : Nat) : Key := { vars := [0], types := [i+1] }
def read (i : Nat) : Rule := { pat := one, reads := [key i], fresh := [⟨3*i+2,0,fun _ => 0⟩] }
def create (n : Nat) : Layer := (List.range n).map base ++ (List.range n).map extra
def family (n : Nat) : Program := [(List.range n).map read,create n]
def alwaysY : Post := { vars := [0], types := fun _ => [0], traces := [(0,0)] }

def Tagged (g : Graph) (i : Nat) := ∃ y ∈ g.nodes, g.cls y = 1 ∧ g.val y = i
def seed (i x : Nat) : Obj := ⟨3*i,[x],i+1,0⟩

theorem hit_one {g b} : Hit one g b ↔ b 0 ∈ g.nodes ∧ g.cls (b 0) = 0 := by
  constructor
  · intro h
    exact ⟨h.live 0 (by simp [one]), by simpa [one] using h.typed 0 (by simp [one])⟩
  · intro h
    constructor <;> simp [one, h]

theorem hit_pair {g b i} : Hit (pair i) g b ↔
    (b 0 ∈ g.nodes ∧ g.cls (b 0) = 0) ∧ (b 1 ∈ g.nodes ∧ g.cls (b 1) = 1 ∧ g.val (b 1) = i) := by
  constructor
  · intro h
    have t := h.typed
    have l := h.live
    have a := h.guard
    simp [pair, values] at t l a
    exact ⟨⟨l.1,t.1⟩,l.2,t.2,a⟩
  · rintro ⟨⟨l,t⟩,m,u,e⟩
    have ne : b 0 ≠ b 1 := by intro a; rw [a,u] at t; contradiction
    constructor <;> simp [pair, values, l,t,m,u,e,ne]

theorem base_present {g b i n} (m : Hit one g b) (hi : i < n) :
    Candidate (run g [create n]) one g b (key i) (seed i (b 0)) := by
  refine ⟨?_, by simp [key,seed], by simp [key,seed], rfl⟩
  exact emit_free (t := [create n]) (r := base i) (f := ⟨3*i,i+1,fun _ => 0⟩)
    (by simp [create]; exact Or.inl ⟨i,hi,rfl⟩) m rfl (by simp [base])

/-- An extra site supplies a distinct target for each B with tag i.
The base always exists. Exhausting both kinds of site proves the converse. -/
theorem unique_iff_missing {g b i n} (m : Hit one g b) (hi : i < n) :
    Unique (Candidate (run g [create n]) one g b (key i)) ↔ ¬ Tagged g i := by
  constructor
  · rintro ⟨x,_,only⟩ ⟨y,hy,ty,vy⟩
    let u : Env := fun j => if j = 0 then b 0 else y
    have h : Hit (pair i) g u := hit_pair.mpr ⟨(hit_one (b := b)).mp m,hy,ty,vy⟩
    let f : Site := ⟨3*i+1,i+1,fun _ => 0⟩
    have c : Candidate (run g [create n]) one g b (key i) (make (pair i) g u f) := by
      refine ⟨?_, by simp [key,make,f], by simp [key, make, pair, u], rfl⟩
      exact emit_free (t := [create n]) (r := extra i) (f := f)
        (by simp [create]; exact Or.inr ⟨i,hi,rfl⟩) h rfl (by simp [extra,f])
    have eq := (only _ c).trans (only _ (base_present m hi)).symm
    have := congrArg (fun z => z.origin.length) eq
    simp [make, pair, seed] at this
  · intro missing
    refine ⟨_,base_present m hi,?_⟩
    intro x hx
    obtain ⟨r, hr, u, hit, f, hf, rfl⟩ := origin hx.1
    have type := hx.2.1
    have tr := hx.2.2.1
    simp [create] at hr
    rcases hr with ⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · simp [base] at hf
      subst f
      simp [make, base, key, one] at type tr
      simp [make, base, seed, one, type, tr]
    · simp [extra] at hf
      subst f
      simp [make, key] at type
      subst j
      exact False.elim (missing ⟨u 1, (hit_pair.mp hit).2⟩)

theorem witness_iff {g b n} (m : Hit one g b) :
    Witness (run g (family n)) alwaysY b ↔ ∃ i < n, ¬ Tagged g i := by
  constructor
  · rintro ⟨w,_,live,_,trace,_⟩
    obtain ⟨node,ty⟩ := live 0 (by simp [alwaysY])
    have tr := trace (0,0) (by simp [alwaysY])
    simp [alwaysY] at ty tr
    rcases node with old|⟨r,hr,u,fire,f,hf,eq⟩
    · obtain ⟨r, hr, u, hit, f, hf, eq⟩ := origin (t := [create n]) old
      rw [eq] at ty
      simp [create] at hr
      rcases hr with ⟨j,_,rfl⟩|⟨j,_,rfl⟩ <;> simp [base,extra] at hf <;>
        subst f <;> simp [make] at ty
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      have bound := List.mem_range.mp hi
      exact ⟨i,bound,(unique_iff_missing (b := u) fire.1 bound).mp (fire.2 (key i) (by simp [read]))⟩
  · rintro ⟨i,hi,miss⟩
    have fire : Fires (run g [create n]) (read i) g b := by
      refine ⟨m,fun k hk => ?_⟩
      simp [read] at hk
      subst k
      exact (unique_iff_missing m hi).mpr miss
    let f : Site := ⟨3*i+2,0,fun _ => 0⟩
    let x := make one g b f
    have node : (run g (family n)).node x :=
      Or.inr ⟨read i, List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,b,fire,f,by simp [read,f],rfl⟩
    refine ⟨fun _ => x, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alwaysY, node, show x.cls = 0 from rfl,
      show x.origin = [b 0] from rfl]

def instanceOf (n : Nat) : Graph :=
  { nodes := List.range (n+1), cls := fun x => if x = n then 0 else 1,
    val := id, edge := fun _ _ _ => False }

theorem legal (n) : Valid schema (instanceOf n) := by
  constructor
  · exact List.nodup_range
  · intro x _
    by_cases h : x = n <;> simp [instanceOf, schema, h]
  · simp [schema]
  · simp [schema]
  · simp [schema, Functional]
  · simp [schema]
  · simp [schema]
  · simp [schema]
  · exact ⟨fun _ => 0, by simp [schema]⟩

theorem bad (n) : ¬ Holds (family n) (instanceOf n) one alwaysY := by
  intro holds
  have m : Hit one (instanceOf n) (fun _ => n) := hit_one.mpr (by simp [instanceOf])
  obtain ⟨i,hi,miss⟩ := (witness_iff m).mp (holds _ m)
  exact miss ⟨i, by simp [instanceOf]; omega, by simp [instanceOf, Nat.ne_of_lt hi], rfl⟩

/-- Count distinct tags plus the A, using n as a separate code for A. -/
theorem smaller {n} {g : Graph} (small : g.nodes.length < n+1) : Holds (family n) g one alwaysY := by
  intro b m
  apply (witness_iff m).mpr
  apply Classical.byContradiction
  intro all
  let code := fun y => if g.cls y = 0 then n else g.val y
  have sub : List.range (n+1) ⊆ g.nodes.map code := by
    intro i hi
    have le := List.mem_range.mp hi
    by_cases e : i = n
    · obtain ⟨live,ty⟩ := hit_one.mp m
      exact List.mem_map.mpr ⟨b 0,live,by simp [code,ty,e]⟩
    · have tag : Tagged g i := Classical.byContradiction (fun h => all ⟨i,by omega,h⟩)
      obtain ⟨y,live,ty,tag⟩ := tag
      exact List.mem_map.mpr ⟨y,live,by simp [code,ty,tag]⟩
  have h := size_subset List.nodup_range sub
  simp at h
  omega

theorem exact_minimum (n : Nat) :
    (∃ g, Valid schema g ∧ g.nodes.length = n+1 ∧ ¬ Holds (family n) g one alwaysY) ∧
    ∀ g : Graph, g.nodes.length < n+1 → Holds (family n) g one alwaysY :=
  ⟨⟨instanceOf n, legal n, List.length_range, bad n⟩, fun _ => smaller⟩

/-- Even the implementation's more generous a = 1 gives only 12.
The numerical parameters are supplied explicitly, not inferred by a parser. -/
def coarse (c m p d a : Nat) := c * (m+p) * d * (a+1)

theorem twelve_fails :
    Bounded schema (family 16) one alwaysY (coarse 2 2 1 1 1) ∧
    ¬ Universal schema (family 16) one alwaysY := by
  constructor
  · intro g _ le
    unfold coarse at le
    exact smaller (by omega)
  · exact fun univ => bad 16 (univ _ (legal 16))

/-- Repeat the refutation with B.tag restricted exactly to 0..15. -/
def finiteSchema (n : Nat) : Schema :=
  { schema with allowed := fun c a => if c = 1 then a < n else a = n }

theorem legal_finite (n) : Valid (finiteSchema n) (instanceOf n) := by
  refine { legal n with data := ?_ }
  intro x hx
  have bound := List.mem_range.mp hx
  by_cases eq : x = n
  · simp [finiteSchema,instanceOf,eq]
  · simp [finiteSchema,instanceOf,eq]; omega

theorem finite_twelve_fails :
    Bounded (finiteSchema 16) (family 16) one alwaysY 12 ∧
    ¬ Universal (finiteSchema 16) (family 16) one alwaysY :=
  ⟨fun _ _ le => smaller (by omega), fun u => bad 16 (u _ (legal_finite 16))⟩

theorem reject_bad : certifiedBound schema (family 16) one 1 = none := by decide

/-- Deleting all extra creators eliminates every ambiguous lookup. -/
def sliced (n : Nat) : Program := [(List.range n).map read,(List.range n).map base]

theorem deletion_fails :
    Universal schema (sliced 16) one alwaysY ∧ ¬ Universal schema (family 16) one alwaysY := by
  refine ⟨?_, twelve_fails.2⟩
  intro g _ b m
  let l := (List.range 16).map base
  have fire : Fires (run g [l]) (read 0) g b := by
    refine ⟨m,fun k hk => ?_⟩
    simp [read] at hk
    subst k
    refine ⟨seed 0 (b 0), ?_, ?_⟩
    · refine ⟨?_, by simp [key,seed], by simp [key,seed], rfl⟩
      exact emit_free (t := [l]) (r := base 0) (f := ⟨0,1,fun _ => 0⟩)
        (by simp [l]; exact ⟨0,by decide,rfl⟩) m rfl (by simp [base])
    · intro x hx
      obtain ⟨r, hr, u, _, f, hf, rfl⟩ := origin hx.1
      simp [l] at hr
      obtain ⟨j,_,rfl⟩ := hr
      simp [base] at hf
      subst f
      have ty := hx.2.1
      have tr := hx.2.2.1
      simp [make, base, key, one] at ty tr
      simp [make, base, one, seed, ty, tr]
  let f : Site := ⟨2,0,fun _ => 0⟩
  let x := make one g b f
  have node : (run g (sliced 16)).node x :=
    Or.inr ⟨read 0,List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩,b,fire,f,by simp [read,f],rfl⟩
  refine ⟨fun _ => x, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alwaysY, node, show x.cls = 0 from rfl,
    show x.origin = [b 0] from rfl]

end DSLTrans.Example

namespace DSLTrans.Example

/-- Put the extra creators into their own middle layer. Moving two sets
of free node producers apart changes neither nodes nor links. -/
def separated (n : Nat) : Program :=
  [(List.range n).map read,(List.range n).map extra,(List.range n).map base]

private theorem join_free (g : Graph) (a c : Layer) (free : ∀ r ∈ c, r.reads = [])
    (noLinks : ∀ r ∈ c, r.edges = []) : run g [c,a] = run g [a ++ c] := by
  have fires : ∀ r ∈ c, ∀ b, Fires (run g [a]) r g b ↔ Fires (run g []) r g b := by
    intro r hr b
    simp [Fires,free r hr]
  have ns : (run g [c,a]).node = (run g [a ++ c]).node := by
    funext x
    apply propext
    constructor
    · rintro (old|⟨r,hr,b,h,rest⟩)
      · rcases old with nope|⟨r,hr,rest⟩
        · exact False.elim nope
        · exact Or.inr ⟨r,List.mem_append_left _ hr,rest⟩
      · exact Or.inr ⟨r,List.mem_append_right _ hr,b,(fires r hr b).mp h,rest⟩
    · rintro (nope|⟨r,hr,b,h,rest⟩)
      · exact False.elim nope
      rcases List.mem_append.mp hr with l|u
      · exact Or.inl (Or.inr ⟨r,l,b,h,rest⟩)
      · exact Or.inr ⟨r,u,b,(fires r u b).mpr h,rest⟩
  have es : (run g [c,a]).edge = (run g [a ++ c]).edge := by
    funext l x y
    apply propext
    constructor
    · rintro (old|⟨r,hr,b,h,e,he,_⟩)
      · rcases old with nope|⟨r,hr,rest⟩
        · exact False.elim nope
        · exact Or.inr ⟨r,List.mem_append_left _ hr,rest⟩
      · simp [noLinks r hr] at he
    · rintro (nope|⟨r,hr,b,h,e,he,rest⟩)
      · exact False.elim nope
      rcases List.mem_append.mp hr with ha|hc
      · exact Or.inl (Or.inr ⟨r,ha,b,h,e,he,rest⟩)
      · simp [noLinks r hc] at he
  exact (congrArg (fun ns => Output.mk ns (run g [c,a]).edge) ns).trans
    (congrArg (Output.mk (run g [a ++ c]).node) es)

theorem layer_deletion_fails :
    Universal (finiteSchema 16) (sliced 16) one alwaysY ∧
    ¬ Universal (finiteSchema 16) (separated 16) one alwaysY := by
  constructor
  · intro g v
    exact deletion_fails.1 g { v with data := by simp [schema] }
  · intro all
    have h := all _ (legal_finite 16)
    have eq : run (instanceOf 16) (separated 16) = run (instanceOf 16) (family 16) := by
      unfold separated family create
      rw [run]
      apply congrArg (fun past => step past (instanceOf 16) ((List.range 16).map read))
      exact join_free _ _ _ (by intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; rfl)
        (by intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; rfl)
    apply bad 16
    unfold Holds at h ⊢
    rw [← eq]; exact h

end DSLTrans.Example
