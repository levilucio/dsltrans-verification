import DSLTrans.Symmetry

/-! Compile injective source tuples into per-class lists of potential creation
keys. A slot ID is a pair (concrete class, index). Only the creation site and
the source tuple enter the index, never the computed payload. -/
namespace DSLTrans.Slots
abbrev Ticket := Nat × List Nat
abbrev Slot := Nat × Nat
abbrev Plan := Nat → List Ticket

def ticket (x : Obj) : Ticket := (x.site,x.origin)
def slot (plan : Plan) (x : Obj) : Slot := (x.cls,(plan x.cls).idxOf (ticket x))

def tuples (domain : Nat → List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | i :: is => (domain i).flatMap fun x =>
    ((tuples domain is).filter (fun tail => !(tail.contains x))).map (x :: ·)

theorem tuples_cover {vars : List Nat} {b : Env} {domain : Nat → List Nat}
    (live : ∀ i ∈ vars, b i ∈ domain i) (nd : (vars.map b).Nodup) :
    vars.map b ∈ tuples domain vars := by
  induction vars with
  | nil => simp [tuples]
  | cons i is ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    exact List.mem_flatMap.mpr ⟨b i,live i (by simp),List.mem_map.mpr
      ⟨is.map b,List.mem_filter.mpr ⟨ih (fun j hj => live j (by simp [hj])) nd.2,
        by simp [nd.1]⟩,rfl⟩⟩

def producers (t : Program) := t.flatten.flatMap fun r => r.fresh.map fun f => (r,f)
def numbered (t : Program) : Bool := decide (((producers t).map fun rf => rf.2.id).Nodup)

def planFor (t : Program) (pool : List Nat) (layout : Nat → Nat) : Plan :=
  fun cls => (producers t).flatMap fun rf =>
    if rf.2.cls = cls then
      (tuples (fun i => pool.filter fun x => (rf.1.pat.types i).contains (layout x))
        rf.1.pat.vars).map fun xs => (rf.2.id,xs)
    else []

def CoversOutput (plan : Plan) (o : Output) := ∀ x, o.node x → ticket x ∈ plan x.cls

theorem covers {g : Graph} {pool} (t : Program) (sub : g.nodes ⊆ pool) :
    CoversOutput (planFor t pool g.cls) (run g t) := by
  intro x hx
  obtain ⟨r, hr, b, m, f, hf, rfl⟩ := origin hx
  refine List.mem_flatMap.mpr ⟨(r,f), List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨f,hf,rfl⟩⟩, ?_⟩
  simp only [make,if_true]
  refine List.mem_map.mpr ⟨r.pat.vars.map b,tuples_cover ?_ m.inj,rfl⟩
  exact fun i hi => List.mem_filter.mpr ⟨sub (m.live i hi),by simpa using m.typed i hi⟩

private theorem same_member {α : Type} {xs : List α} {f : α → Nat} (nd : (xs.map f).Nodup)
    {x y : α} (a : x ∈ xs) (b : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|byy
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨y,byy,eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨x,ax,eq⟩))
    · exact ih nd.2 ax byy

theorem ticket_inj {t g x y} (num : numbered t) (hx : (run g t).node x)
    (hy : (run g t).node y) (eq : ticket x = ticket y) : x = y := by
  obtain ⟨r,hr,b,_,f,hf,rfl⟩ := origin hx
  obtain ⟨z,hz,c,_,j,hj,rfl⟩ := origin hy
  have a : (r,f) ∈ producers t := List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
  have d : (z,j) ∈ producers t := List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
  simp only [ticket,make,Prod.mk.injEq] at eq
  unfold numbered at num
  have e := same_member (of_decide_eq_true num) a d eq.1
  cases e
  simp [make,values,eq.2]

private theorem index_inj {xs : List Ticket} {x y} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : xs.idxOf x = xs.idxOf y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    by_cases ex : z = x <;> by_cases ey : z = y
    · exact ex.symm.trans ey
    · simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_pos,if_neg,ex,ey,Nat.add_right_cancel_iff] at eq <;> simp_all
    · simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_pos,if_neg,ex,ey,Nat.add_right_cancel_iff] at eq <;> simp_all
    · simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,if_pos,if_neg,ex,ey,Nat.add_right_cancel_iff] at eq; simp at eq
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ex))
        ((List.mem_cons.mp hy).resolve_left (Ne.symm ey)) eq

structure Faithful (o : Output) (cap : Nat → Nat) (alloc : Obj → Slot) : Prop where
  typed : ∀ x, o.node x → (alloc x).1 = x.cls
  fits : ∀ x, o.node x → (alloc x).2 < cap x.cls
  inj : ∀ x, o.node x → ∀ y, o.node y → alloc x = alloc y → x = y

theorem dedicated {t g cap plan} (num : numbered t) (cover : CoversOutput plan (run g t))
    (fits : ∀ c, (plan c).length ≤ cap c) :
    Faithful (run g t) cap (slot plan) := by
  refine ⟨fun _ _ => rfl, fun x h =>
    Nat.lt_of_lt_of_le (List.idxOf_lt_length (cover x h)) (fits x.cls), ?_⟩
  intro x hx y hy eq
  simp only [slot,Prod.mk.injEq] at eq
  have m := cover x hx
  have e := eq.2
  rw [eq.1] at e m
  exact ticket_inj num hx hy (index_inj m (cover y hy) e)

/-- Mixed allocation uses dedicated slots only in classes with sufficient
capacity. Other classes keep the original allocation. -/
def mixed (plan : Plan) (cap : Nat → Nat) (old : Obj → Slot) (x : Obj) :=
  if (plan x.cls).length ≤ cap x.cls then slot plan x else old x

theorem fallback {t g cap plan old} (num : numbered t) (cover : CoversOutput plan (run g t))
    (valid : Faithful (run g t) cap old) :
    Faithful (run g t) cap (mixed plan cap old) := by
  have safe := dedicated num cover (cap := fun c => (plan c).length) (fun _ => Nat.le_refl _)
  have ty : ∀ x, (run g t).node x → (mixed plan cap old x).1 = x.cls := by
    intro x h
    unfold mixed
    split
    · exact rfl
    · exact valid.typed _ h
  refine ⟨ty, ?_, ?_⟩
  · intro x h
    unfold mixed
    split
    · rename_i le; exact Nat.lt_of_lt_of_le (safe.fits _ h) le
    · exact valid.fits _ h
  · intro x hx y hy eq
    have same := (ty x hx).symm.trans ((congrArg Prod.fst eq).trans (ty y hy))
    unfold mixed at eq
    rw [same] at eq
    split at eq
    · exact safe.inj _ hx _ hy eq
    · exact valid.inj _ hx _ hy eq

/-- Slot semantics with exact live cells. Each live slot decodes to its
unique object. Edges and traces are queried through the decoded endpoints. -/
def InSlots (o : Output) (q : Post) (b : Env) (alloc : Obj → Slot) :=
  ∃ (j : Nat → Slot) (decode : Slot → Obj), (q.vars.map j).Nodup ∧
    (∀ i ∈ q.vars, alloc (decode (j i)) = j i ∧ o.node (decode (j i)) ∧
      (decode (j i)).cls ∈ q.types i) ∧
    (∀ e ∈ q.links, e.1 ∈ q.vars ∧ e.2.2 ∈ q.vars ∧
      o.edge e.2.1 (decode (j e.1)) (decode (j e.2.2))) ∧
    (∀ e ∈ q.traces, e.1 ∈ q.vars ∧ b e.2 ∈ (decode (j e.1)).origin) ∧
    q.guard ((q.vars.map (decode ∘ j)).map Obj.val) = true

theorem slot_equiv {o cap alloc} (ok : Faithful o cap alloc) (q b) :
    InSlots o q b alloc ↔ Witness o q b := by
  classical
  constructor
  · rintro ⟨j,d,nd,ns,es,tr,guard⟩
    refine ⟨d ∘ j,?_,fun i hi => (ns i hi).2,es,tr,guard⟩
    unfold List.Nodup at *
    rw [List.pairwise_map] at nd ⊢
    refine nd.imp_of_mem ?_
    intro x y hx hy ne eq
    apply ne
    exact (ns x hx).1.symm.trans ((congrArg alloc eq).trans (ns y hy).1)
  · rintro ⟨w,nd,ns,es,tr,guard⟩
    let d := fun j => if h : ∃ x, o.node x ∧ alloc x = j then h.choose else w 0
    have dec : ∀ i ∈ q.vars, d (alloc (w i)) = w i := by
      intro i hi
      have ex : ∃ x, o.node x ∧ alloc x = alloc (w i) := ⟨_,(ns i hi).1,rfl⟩
      simp only [d,dif_pos ex]
      exact ok.inj _ ex.choose_spec.1 _ (ns i hi).1 ex.choose_spec.2
    refine ⟨alloc ∘ w,d,?_,?_,?_,?_,?_⟩
    · unfold List.Nodup at *
      rw [List.pairwise_map] at nd ⊢
      exact nd.imp_of_mem (fun hx hy ne eq => ne (ok.inj _ (ns _ hx).1 _ (ns _ hy).1 eq))
    · intro i hi
      simpa only [Function.comp_apply,dec i hi,true_and] using And.intro (Eq.refl (alloc (w i))) (ns i hi)
    · intro e he
      obtain ⟨l,r,h⟩ := es e he
      exact ⟨l,r,by simpa only [Function.comp_apply,dec _ l,dec _ r] using h⟩
    · intro e he
      obtain ⟨l,h⟩ := tr e he
      exact ⟨l,by simpa only [Function.comp_apply,dec _ l] using h⟩
    · rw [show q.vars.map (d ∘ (alloc ∘ w)) = q.vars.map w from List.map_congr_left dec]
      exact guard

theorem mixed_equiv {t g cap plan old} (num : numbered t) (cover : CoversOutput plan (run g t))
    (valid : Faithful (run g t) cap old) (q b) :
    InSlots (run g t) q b (mixed plan cap old) ↔ InSlots (run g t) q b old :=
  (slot_equiv (fallback num cover valid) q b).trans (slot_equiv valid q b).symm

end DSLTrans.Slots
