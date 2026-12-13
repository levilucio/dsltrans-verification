import DSLTrans.Closure
import DSLTrans.Projection

namespace DSLTrans

def Universal (s : Schema) (t : Program) (p : Pattern) (q : Post) :=
  ∀ g, Valid s g → Holds t g p q

def Bounded (s : Schema) (t : Program) (p : Pattern) (q : Post) (n : Nat) :=
  ∀ g, Valid s g → g.nodes.length ≤ n → Holds t g p q

def certifiedBound (s : Schema) (t : Program) (p : Pattern) (depth : Nat) : Option Nat :=
  if checkProgram s t && depthOK s p depth then some (cutoff s p depth) else none

/-- Only sources are bounded. Target objects are never truncated. -/
theorem cutoff_correct {s t p depth n}
    (ok : certifiedBound s t p depth = some n) (q : Post) :
    Universal s t p q ↔ Bounded s t p q n := by
  unfold certifiedBound at ok
  split at ok
  · rename_i checks
    rw [Bool.and_eq_true] at checks
    cases ok
    refine ⟨fun all g v _ => all g v, ?_⟩
    intro bounded g v b m
    obtain ⟨h, vh, sub, mh, small⟩ := small_input v m checks.2
    exact (bounded h vh small b mh).up (checked_stable checks.1 v sub)
  · contradiction

/-- A bad pre-match survives restriction. The conclusion supplies a legal input,
not merely a subgraph on which a post-pattern cannot be found. -/
theorem small_violation {s t p q depth n g b}
    (ok : certifiedBound s t p depth = some n) (v : Valid s g)
    (m : Hit p g b) (bad : ¬ Witness (run g t) q b) :
    ∃ h, Valid s h ∧ Sub h g ∧ h.nodes.length ≤ n ∧ Hit p h b ∧ ¬ Witness (run h t) q b := by
  unfold certifiedBound at ok
  split at ok
  · rename_i checks
    rw [Bool.and_eq_true] at checks
    cases ok
    obtain ⟨h, vh, sub, mh, small⟩ := small_input v m checks.2
    exact ⟨h,vh,sub,small,mh,fun w => bad (w.up (checked_stable checks.1 v sub))⟩
  · contradiction

/-- A coverage obligation for a family of partial input cases. No depth
or global stability check is required for this one-sided proof rule. -/
def Covers (s : Schema) (p : Pattern) (cases : Graph → Prop) :=
  ∀ g, Valid s g → ∀ b, Hit p g b → ∃ h, cases h ∧ Sub h g ∧ Hit p h b

theorem certificate_sound {s t p q cases} (cover : Covers s p cases)
    (passes : ∀ h, cases h → Holds (project s t) h p q) : Universal s t p q := by
  intro g v b m
  obtain ⟨h, hc, e, hit⟩ := cover g v b m
  exact (passes h hc b hit).up (projection v e t)

theorem replay_sound {s t p q g b} (v : Valid s g) (m : Hit p g b)
    (bad : ¬ Witness (run g t) q b) : ¬ Universal s t p q :=
  fun proof => bad (proof g v b m)

end DSLTrans
