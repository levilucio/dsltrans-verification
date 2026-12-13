import DSLTrans.Slots

/-! The capacity test used for canonical slots. Group variables by declared
source type. For repeated occurrences the available count decreases by one.
Types may overlap. Cross-group aliases only overestimate the required space. -/
namespace DSLTrans.Slots

abbrev Pool := Types → List Nat

def takeOut (pool : Pool) (c : Types) (x : Nat) : Pool :=
  fun d => if d = c then (pool d).erase x else pool d

def consume (sizes : Types → Nat) (c : Types) :=
  fun d => if d = c then sizes d - 1 else sizes d

def ways (sizes : Types → Nat) : List Types → Nat
  | [] => 1
  | c :: cs => sizes c * ways (consume sizes c) cs

def rows (pool : Pool) : List Types → List (List Nat)
  | [] => [[]]
  | c :: cs => (pool c).flatMap fun x => (rows (takeOut pool c x) cs).map (x :: ·)

private theorem flat_count {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (len : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,len x (by simp),
      ih (fun y hy => len y (by simp [hy])),List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem rows_length (pool : Pool) (cs : List Types) :
    (rows pool cs).length = ways (fun c => (pool c).length) cs := by
  induction cs generalizing pool with
  | nil => rfl
  | cons c cs ih =>
    rw [rows,ways]
    apply flat_count
    intro x hx
    rw [List.length_map,ih]
    congr 1
    funext d
    by_cases h : d = c
    · subst d; simp [takeOut,consume,List.length_erase_of_mem hx]
    · simp [takeOut,consume,h]

theorem rows_cover {vars : List Nat} {b : Env} {pool : Pool} {types : Nat → Types}
    (live : ∀ i ∈ vars, b i ∈ pool (types i)) (nd : (vars.map b).Nodup) :
    vars.map b ∈ rows pool (vars.map types) := by
  induction vars generalizing pool with
  | nil => simp [rows]
  | cons i is ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,List.map_cons,rows]
    refine List.mem_flatMap.mpr ⟨b i,live i (by simp),List.mem_map.mpr ⟨_,ih ?_ nd.2,rfl⟩⟩
    intro j hj
    have ne : b j ≠ b i := fun eq => nd.1 (List.mem_map.mpr ⟨j,hj,eq⟩)
    have old := live j (by simp [hj])
    unfold takeOut
    split
    · exact (List.mem_erase_of_ne ne).mpr old
    · exact old

def countedPlan (t : Program) (pool : Pool) : Plan :=
  fun c => (producers t).flatMap fun rf =>
    if rf.2.cls = c then
      (rows pool (rf.1.pat.vars.map rf.1.pat.types)).map fun xs => (rf.2.id,xs)
    else []

def required (t : Program) (sizes : Types → Nat) (c : Nat) : Nat :=
  ((producers t).map fun rf =>
    if rf.2.cls = c then ways sizes (rf.1.pat.vars.map rf.1.pat.types) else 0).sum

theorem counted_length (t pool c) :
    (countedPlan t pool c).length = required t (fun tc => (pool tc).length) c := by
  unfold countedPlan required
  induction producers t with
  | nil => rfl
  | cons rf rest ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    split <;> simp [rows_length]

theorem counted_cover {g : Graph} {pool : Pool} (t : Program)
    (sub : ∀ x ∈ g.nodes, ∀ cs : Types, g.cls x ∈ cs → x ∈ pool cs) :
    CoversOutput (countedPlan t pool) (run g t) := by
  intro x hx
  obtain ⟨r, hr, b, m, f, hf, rfl⟩ := origin hx
  refine List.mem_flatMap.mpr ⟨(r,f), List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨f,hf,rfl⟩⟩, ?_⟩
  simp only [make,if_true]
  refine List.mem_map.mpr ⟨r.pat.vars.map b,rows_cover ?_ m.inj,rfl⟩
  exact fun i hi => sub _ (m.live i hi) _ (m.typed i hi)

/-- The numeric capacity comparison can replace construction of the
candidate list when choosing a strategy. -/
def fastAllocation (t : Program) (pool : Pool) (cap : Nat → Nat) (old : Obj → Slot) (x : Obj) :=
  if required t (fun tc => (pool tc).length) x.cls ≤ cap x.cls
  then slot (countedPlan t pool) x else old x

theorem capacity_equiv {t} {g : Graph} {cap old} {pool : Pool} (num : numbered t)
    (sub : ∀ x ∈ g.nodes, ∀ cs : Types, g.cls x ∈ cs → x ∈ pool cs)
    (valid : Faithful (run g t) cap old) (q b) :
    InSlots (run g t) q b (fastAllocation t pool cap old) ↔ InSlots (run g t) q b old := by
  have eq : fastAllocation t pool cap old = mixed (countedPlan t pool) cap old := by
    funext x
    simp only [fastAllocation,mixed,counted_length]
  rw [eq]
  exact mixed_equiv num (counted_cover t sub) valid q b

theorem repeated : ways (fun _ => 4) [[0],[1],[0],[0]] = 4 * 4 * 3 * 2 := by decide
theorem exhausted : ways (fun _ => 2) [[0],[0],[0]] = 0 := by decide

end DSLTrans.Slots
