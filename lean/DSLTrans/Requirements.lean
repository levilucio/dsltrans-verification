import DSLTrans.Absence

/-!
Semantic patterns over a fixed translation snapshot. The English dictionary
selects relations. Theorems below concern those relations, not the parsing
of arbitrary English or the correctness of a particular dictionary.
-/
namespace DSLTrans.Requirements
open Counting

/-- All occurrences of a relation must come from this single rule and
these two fresh sites. No target multiplicity assumption is needed. -/
def soleEmitter (t : Program) (n : Nat) (r : Rule) (a c : Site) :=
  ∀ s ∈ t.flatten, ∀ e ∈ s.edges, e.rel = n →
    s = r ∧ e.src = .fresh a ∧ e.dst = .fresh c

private theorem fixedChild {t g n r a c i x y v} (only : soleEmitter t n r a c)
    (one : r.pat.vars = [i]) (link : (run g t).edge n x y) (tr : v ∈ x.origin) :
    y = Obj.mk c.id [v] c.cls (c.value [g.val v]) := by
  induction t with
  | nil => exact False.elim link
  | cons layer past ih =>
    rcases link with old|⟨s,hs,u,_,e,he,eq,l,h⟩
    · exact ih (fun s hs => only s (by simp [hs])) old
    obtain ⟨rfl,src,dst⟩ := only s (by simp [hs]) e he eq
    rw [src] at l
    rw [dst] at h
    obtain ⟨_,rfl⟩ := l
    obtain ⟨_,rfl⟩ := h
    simp [make,one] at tr
    simp [make,values,one,tr]

theorem singleChild {t g n r a c i x y j q b k} (only : soleEmitter t n r a c)
    (one : r.pat.vars = [i]) (link : (x,n,y) ∈ q.links) (tr : (x,j) ∈ q.traces)
    (pos : 1 ≤ k) : ¬ AtLeast (run g t) q b y (k+1) := by
  rintro ⟨xs,len,nd,each⟩
  have sub : xs ⊆ [Obj.mk c.id [b j] c.cls (c.value [g.val (b j)])] := by
    intro z hz
    obtain ⟨_,w,m,rfl⟩ := each z hz
    exact List.mem_singleton.mpr (fixedChild only one (m.2.2.1 _ link).2.2
      (m.2.2.2.1 _ tr).2)
  have size := size_subset nd sub
  simp [len] at size
  omega

/-- Root projection existentially hides all other post variables. -/
def roots (o : Output) (q : Post) (b : Env) (x : Nat) (z : Obj) :=
  x ∈ q.vars ∧ ∃ w, Match o q b w ∧ w x = z

theorem exactlyOne {o q b x} :
    Unique (roots o q b x) ↔ AtLeast o q b x 1 ∧ ¬ AtLeast o q b x 2 := by
  constructor
  · rintro ⟨a,ha,only⟩
    refine ⟨⟨[a],rfl,by simp,fun y hy => (List.mem_singleton.mp hy).symm ▸ ha⟩,?_⟩
    rintro ⟨ys,len,nd,each⟩
    have sub : ys ⊆ [a] := fun y hy => List.mem_singleton.mpr (only y (each y hy))
    have bad := size_subset nd sub
    simp [len] at bad
  · rintro ⟨⟨ys,len,_,each⟩,upper⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil ys (show ys ≠ [] by intro h; simp [h] at len)
    refine ⟨a, each a ha, ?_⟩
    intro y hy
    apply Classical.byContradiction
    intro ne
    apply upper
    refine ⟨[y,a],rfl,by simp [ne],?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact hy
    · exact each _ ha

theorem absent {o q b x} (hx : x ∈ q.vars) :
    (¬ Witness o q b) ↔ ¬ ∃ z, roots o q b x z := by
  constructor
  · rintro no ⟨z,_,w,m,_⟩
    exact no ⟨w,m⟩
  · rintro no ⟨w,m⟩
    exact no ⟨w x,hx,w,m,rfl⟩

variable {I : Type}

/-- "Its own" denotes a total injective function represented by a relation. -/
def Own (R : I → Obj → Prop) :=
  ∃ f : I → Obj, (∀ i j, f i = f j → i = j) ∧ ∀ i y, R i y ↔ y = f i

def Separated (R : I → Obj → Prop) :=
  ∀ i j, i ≠ j → ¬ ∃ y, R i y ∧ R j y

theorem own {R : I → Obj → Prop} :
    Own R ↔ (∀ i, Unique (R i)) ∧ Separated R := by
  constructor
  · rintro ⟨f,inj,h⟩
    refine ⟨fun i => ⟨f i, (h i _).mpr rfl, fun y => (h i y).mp⟩,?_⟩
    rintro i j ne ⟨y,a,b⟩
    exact ne (inj i j (((h i y).mp a).symm.trans ((h j y).mp b)))
  · rintro ⟨one,sep⟩
    let f := fun i => (one i).choose
    have live : ∀ i, R i (f i) := fun i => (one i).choose_spec.1
    refine ⟨f,?_,fun i y => ⟨(one i).choose_spec.2 y, fun eq => eq.symm ▸ live i⟩⟩
    intro i j eq
    apply Classical.byContradiction
    intro ne
    exact sep i j ne ⟨f i,live i,eq.symm ▸ live j⟩

/-- One source role is fixed here. Child domains may include untraced
states. Membership uses the same representative as the full count. -/
def ContainsOnly (O B : Obj → Prop) (C : Obj → Obj → Prop) :=
  ∃ o b, (∀ x, O x ↔ x = o) ∧ (∀ x, B x ↔ x = b) ∧ (∀ x, C o x ↔ x = b)

theorem only {O B : Obj → Prop} {C : Obj → Obj → Prop} :
    ContainsOnly O B C ↔ Unique O ∧ Unique B ∧
      Unique (fun b => B b ∧ ∃ o, O o ∧ C o b) ∧ Unique (fun x => ∃ o, O o ∧ C o x) := by
  constructor
  · rintro ⟨o,b,ho,hb,hc⟩
    have u := (ho o).mpr rfl
    have v := (hb b).mpr rfl
    have h := (hc b).mpr rfl
    refine ⟨⟨o,u,fun x => (ho x).mp⟩, ⟨b,v,fun x => (hb x).mp⟩,
      ⟨b,⟨v,o,u,h⟩,fun x hx => (hb x).mp hx.1⟩, b,⟨o,u,h⟩,?_⟩
    rintro x ⟨a,ha,hx⟩
    exact (hc x).mp (by rwa [← (ho a).mp ha])
  · rintro ⟨⟨o,u,fu⟩,⟨b,v,fv⟩,⟨y,⟨hy,a,ha,e⟩,_⟩,⟨z,_,fz⟩⟩
    have h : C o b := by rwa [← fu _ ha, ← fv _ hy]
    refine ⟨o,b,fun x => ⟨fu x,fun eq => eq.symm ▸ u⟩,
      fun x => ⟨fv x,fun eq => eq.symm ▸ v⟩,?_⟩
    intro x
    exact ⟨fun hx => (fz x ⟨o,u,hx⟩).trans (fz b ⟨o,u,h⟩).symm,fun eq => eq.symm ▸ h⟩

/-- The same scope, count predicate and output relation are used in each branch. -/
theorem otherwise {G : Type} (guards : List G) (test : G → Prop) (positive zero : Prop) :
    ((∀ g ∈ guards, test g) → positive) ∧ (¬ (∀ g ∈ guards, test g) → zero) ↔
      ((∀ g ∈ guards, test g) → positive) ∧ (∀ g ∈ guards, ¬ test g → zero) := by
  constructor
  · exact fun h => ⟨h.1,fun g hg no => h.2 (fun all => no (all g hg))⟩
  · rintro ⟨pos,neg⟩
    refine ⟨pos,fun missing => ?_⟩
    apply Classical.byContradiction
    intro nz
    apply missing
    intro g hg
    apply Classical.byContradiction
    intro no
    exact nz (neg g hg no)

def share {K : Type} [DecidableEq K] : List K → List K
  | [] => []
  | k :: ks => if k ∈ ks then share ks else k :: share ks

theorem sharing {K : Type} [DecidableEq K] (keys : List K) (holds : K → Prop) :
    (∀ k ∈ share keys, holds k) ↔ ∀ k ∈ keys, holds k := by
  induction keys with
  | nil => simp [share]
  | cons k ks ih =>
    by_cases h : k ∈ ks
    · simp only [share, if_pos h, ih, List.forall_mem_cons]
      exact ⟨fun all => ⟨all k h,all⟩,And.right⟩
    · simp [share,h,ih]

/-- One complete match binds every shared vertex of a connection. -/
theorem connected {o q b x} (hx : x ∈ q.vars) :
    Witness o q b ↔ AtLeast o q b x 1 := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨[w x],rfl,by simp,?_⟩
    intro z hz
    exact ⟨hx,w,h,(List.mem_singleton.mp hz).symm⟩
  · rintro ⟨ys,len,_,each⟩
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil ys (by intro h; simp [h] at len)
    obtain ⟨_,w,h,_⟩ := each z hz
    exact ⟨w,h⟩

/-- Controlled phrases after scope and vocabulary resolution. I can be
the subtype of eligible source bindings. G indexes the tests of a guard.
Projection and dictionary interpretation are supplied by the caller. -/
inductive Phrase (I G : Type) where
  | own (O : I → Obj → Prop)
  | singleton (O B : I → Obj → Prop) (C : Obj → Obj → Prop)
  | partition (guards : List G) (test : I → G → Prop) (positive zero : I → Prop)
  | incidence (source target : I → Prop)

def meaning {G : Type} : Phrase I G → Prop
  | .own O => Own O
  | .singleton O B C => Own O ∧ ∀ i, ContainsOnly (O i) (B i) C
  | .partition guards test pos zero => ∀ i,
      ((∀ g ∈ guards, test i g) → pos i) ∧ (¬ (∀ g ∈ guards, test i g) → zero i)
  | .incidence S T => ∀ i, S i ↔ T i

/-- Compile into conjunctions of obligations. The zero case for each
failed test retains the entire tuple and the same output relation.
Incidence excludes additional connections only within the given scope. -/
def compile {G : Type} : Phrase I G → List Prop
  | .own O => [∀ i, Unique (O i), Separated O]
  | .singleton O B C =>
      [∀ i, Unique (O i), Separated O, ∀ i, Unique (B i),
       ∀ i, Unique (fun x => B i x ∧ ∃ o, O i o ∧ C o x),
       ∀ i, Unique (fun x => ∃ o, O i o ∧ C o x)]
  | .partition guards test pos zero =>
      (∀ i, (∀ g ∈ guards, test i g) → pos i) ::
        guards.map (fun g => ∀ i, ¬ test i g → zero i)
  | .incidence S T => [∀ i, S i → T i, ∀ i, ¬ S i → ¬ T i]

theorem compileCorrect {G : Type} (p : Phrase I G) :
    meaning p ↔ ∀ a ∈ compile p, a := by
  cases p with
  | own O => simp only [meaning,compile,own,List.forall_mem_cons]; simp
  | singleton O B C =>
    simp only [meaning,compile,own,only,forall_and,List.forall_mem_cons]; simp
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  | partition gs test pos zero =>
    simp only [meaning,compile,List.forall_mem_cons,List.forall_mem_map,otherwise]
    exact ⟨fun h => ⟨fun i => (h i).1,fun g hg i => (h i).2 g hg⟩,
      fun h i => ⟨h.1 i,fun g hg => h.2 g hg i⟩⟩
  | incidence S T =>
    simp only [meaning,compile,List.forall_mem_cons]; simp
    exact ⟨fun h => ⟨fun i => (h i).mp,fun i ns t => ns ((h i).mpr t)⟩,
      fun h i => ⟨h.1 i,fun t => Classical.byContradiction fun ns => h.2 i ns t⟩⟩

end DSLTrans.Requirements
