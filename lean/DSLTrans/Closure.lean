import DSLTrans.Graph

/-! A depth certificate is checked only on reachable types. Every recursive
call spends one level. A positive lower multiplicity costs that many branches,
including when they may ultimately share objects. -/
namespace DSLTrans

def worst (f : Nat → Nat) : Types → Nat
  | [] => 0
  | x :: xs => max (f x) (worst f xs)

theorem worst_ge {x xs} (f : Nat → Nat) (hx : x ∈ xs) : f x ≤ worst f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [worst]
    rcases List.mem_cons.mp hx with e|m
    · subst y; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

def cost (s : Schema) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, c => 1 + ((s.need c).map (fun d => d.lower * worst (cost s k) d.types)).sum

def reaches (s : Schema) : Nat → Types → Bool
  | 0, cs => cs.isEmpty
  | k+1, cs => cs.all fun c => (s.need c).all fun d =>
      d.lower == 0 || reaches s k d.types

def depthOK (s : Schema) (p : Pattern) (k : Nat) :=
  p.vars.all fun i => reaches s k (p.types i)

def cutoff (s : Schema) (p : Pattern) (k : Nat) :=
  (p.vars.map fun i => worst (cost s k) (p.types i)).sum

/-- Combine independently built closures without requiring disjointness. -/
private theorem bundle {α : Type} {s : Schema} {g : Graph} (xs : List α)
    (w : α → Nat) (P : α → List Nat → Prop)
    (mono : ∀ i a b, a ⊆ b → P i a → P i b)
    (one : ∀ i ∈ xs, ∃ a, Closed s g a ∧ a.length ≤ w i ∧ P i a) :
    ∃ a, Closed s g a ∧ a.length ≤ (xs.map w).sum ∧ ∀ i ∈ xs, P i a := by
  induction xs with
  | nil => exact ⟨[], by simp [Closed], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ca, la, pa⟩ := one x (by simp)
    obtain ⟨b, cb, lb, pb⟩ := ih (fun i m => one i (by simp [m]))
    refine ⟨a ++ b, ca.join cb, by simpa using Nat.add_le_add la lb, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e|m
    · subst i; exact mono x a _ (by simp) pa
    · exact mono i b _ (by simp) (pb i m)

private theorem grow {s g} (v : Valid s g) (k : Nat) {cs : Types} (ok : reaches s k cs)
    {x : Nat} (live : x ∈ g.nodes) (typed : g.cls x ∈ cs) :
    ∃ a, Closed s g a ∧ a.length ≤ worst (cost s k) cs ∧ x ∈ a := by
  induction k generalizing cs x with
  | zero => cases cs <;> simp_all [reaches]
  | succ k ih =>
    have step := List.all_eq_true.mp (show cs.all _ = true from ok) _ typed
    have children : ∀ d ∈ s.need (g.cls x),
        ∃ a, Closed s g a ∧ a.length ≤ d.lower * worst (cost s k) d.types ∧ Supply g x d a := by
      intro d hd
      obtain ⟨ys, nd, len, sub, links⟩ := v.lower x live d hd
      obtain ⟨a, ca, la, pa⟩ := bundle (s := s) (g := g) ys
        (fun _ => worst (cost s k) d.types) (fun y b => y ∈ b)
        (fun _ _ _ e m => e m) (by
          intro y hy
          have pos := List.length_pos_of_mem hy
          have ne : d.lower ≠ 0 := by omega
          have child := List.all_eq_true.mp step d hd
          simp [ne] at child
          exact ih child (sub hy) (links y hy).1)
      refine ⟨a, ca, ?_, ys, nd, len, fun y m => pa y m, links⟩
      have eq : ∀ zs : List Nat, (zs.map fun _ => worst (cost s k) d.types).sum =
          zs.length * worst (cost s k) d.types := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zs hz => simp [hz, Nat.add_mul, Nat.add_comm]
      rw [eq, len] at la
      exact la
    obtain ⟨a, ca, la, pa⟩ := bundle (s.need (g.cls x))
      (fun d => d.lower * worst (cost s k) d.types) (Supply g x)
      (fun _ _ _ e m => m.weaken e) children
    refine ⟨[x] ++ a, ?_, Nat.le_trans ?_ (worst_ge _ typed), by simp⟩
    · intro y hy
      rcases List.mem_cons.mp hy with e|m
      · subst y; exact ⟨live, fun d hd => (pa d hd).weaken (by simp)⟩
      · exact ⟨(ca y m).1, fun d hd => ((ca y m).2 d hd).weaken (by simp)⟩
    · rw [List.length_append, cost]; exact Nat.add_le_add_left la 1

/-- Retain the actual violating binding, including its values and links. -/
theorem small_input {s g p b k} (v : Valid s g) (m : Hit p g b) (ok : depthOK s p k) :
    ∃ h, Valid s h ∧ Sub h g ∧ Hit p h b ∧ h.nodes.length ≤ cutoff s p k := by
  obtain ⟨bag, closed, size, keep⟩ := bundle (s := s) (g := g) p.vars
    (fun i => worst (cost s k) (p.types i)) (fun i a => b i ∈ a)
    (fun _ _ _ e hm => e hm)
    (fun i hi => grow v k (List.all_eq_true.mp ok i hi) (m.live i hi) (m.typed i hi))
  obtain ⟨h, vh, sub, induced, kept, bound⟩ := restrict_valid v closed
  refine ⟨h, vh, sub, m.down sub induced.link ?_, Nat.le_trans bound size⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact kept (keep i hi)

end DSLTrans
