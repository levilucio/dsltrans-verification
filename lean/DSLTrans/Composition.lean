import DSLTrans.Sparse
import DSLTrans.Certificates
import DSLTrans.Factoring

namespace DSLTrans
open Slots

/-- Compose source reduction and target allocation. The slot budget here
is the actual length of each class's candidate list over the live source.
The same result works for a larger pool of unused source IDs by 'covers'. -/
theorem optimized_cutoff {s t p depth n} (ok : certifiedBound s t p depth = some n)
    (num : numbered t) (q : Post) :
    Universal s t p q ↔
    ∀ g, Valid s g → g.nodes.length ≤ n → ∀ b, Hit p g b →
      p.vars.map b = List.range p.vars.length →
      InSlots (run g t) q b (slot (planFor t g.nodes g.cls)) := by
  rw [cutoff_canonical ok]
  have equiv : ∀ (g : Graph) b, InSlots (run g t) q b (slot (planFor t g.nodes g.cls)) ↔
      Witness (run g t) q b := by
    intro g b
    have cover := covers (g := g) (pool := g.nodes) t (fun _ x => x)
    exact slot_equiv (dedicated num cover (cap := fun c =>
      (planFor t g.nodes g.cls c).length) (fun _ => Nat.le_refl _)) q b
  exact ⟨fun h g v le b m eq => (equiv g b).mpr (h g v le b m eq),
    fun h g v le b m eq => (equiv g b).mp (h g v le b m eq)⟩

/-- Choose one canonical live list for every size. Together with a finite
attribute domain and finite relation vocabulary this bounds the input data
that can be observed. Slot names are not one more source of unboundedness. -/
theorem normalized_sources {s t p depth n} (ok : certifiedBound s t p depth = some n)
    (q : Post) :
    Universal s t p q ↔
    ∀ k ≤ n, ∀ g, Valid s g → g.nodes = List.range k → Holds t g p q := by
  rw [cutoff_correct ok]
  constructor
  · intro test k le g v eq
    exact test g v (by simpa [eq] using le)
  · intro test g v le b m
    apply Classical.byContradiction
    intro bad
    have same : g.nodes.map (fun _ => 0) = (List.range g.nodes.length).map (fun _ => 0) := by
      simp [List.map_const']
    obtain ⟨π,map,_⟩ := Perm.align _ v.distinct List.nodup_range same
    exact π.bad bad (test _ le _ (π.valid v) map _ (π.hit m))

/-- The two sources of conclusive answers in the repair. SMT candidates
are deliberately absent from the trusted evidence. -/
inductive Evidence (s : Schema) (t : Program) (p : Pattern) (q : Post) : Bool → Prop where
  | positive (proof : ∀ cls val b, Hit p (Certificates.seed p b cls val) b →
      Certificates.Proof s t q b (Certificates.seed p b cls val)) : Evidence s t p q true
  | negative {g b} (valid : Valid s g) (hit : Hit p g b)
      (bad : ¬ Witness (run g t) q b) : Evidence s t p q false

theorem evidence_sound {s t p q yes} (proof : Evidence s t p q yes) :
    yes = true ↔ Universal s t p q := by
  cases proof with
  | positive cert => exact ⟨fun _ => Certificates.all_seeds cert,fun _ => rfl⟩
  | negative v m bad => exact ⟨by simp,fun all => False.elim (replay_sound v m bad all)⟩

end DSLTrans
