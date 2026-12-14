import Lean
import DSLTrans

/-! Run with lake env lean Audit.lean after building the library. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut total := 0
  for (name, info) in env.constants.toList do
    if (`DSLTrans).isPrefixOf name then
      if info.isTheorem then
        total := total + 1
        for ax in (← collectAxioms name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
  if total == 0 then throwError "no DSLTrans proofs loaded"
  logInfo m!"Audited {total} DSLTrans theorem declarations including generated lemmas."

#print axioms DSLTrans.cutoff_correct
#print axioms DSLTrans.checked_stable
#print axioms DSLTrans.Certificates.all_seeds
#print axioms DSLTrans.Example.exact_minimum
#print axioms DSLTrans.Example.finite_twelve_fails
#print axioms DSLTrans.Example.layer_deletion_fails
#print axioms DSLTrans.optimized_cutoff
#print axioms DSLTrans.Slots.mixed_equiv
#print axioms DSLTrans.Factoring.factor_independent
#print axioms DSLTrans.sparse_exact
#print axioms DSLTrans.Checks.owner_optimized
#print axioms DSLTrans.Slots.capacity_equiv
#print axioms DSLTrans.repeat_neutral
#print axioms DSLTrans.Counting.lower_cutoff
#print axioms DSLTrans.Counting.upper_cutoff
#print axioms DSLTrans.Counting.exact_cutoff
#print axioms DSLTrans.Counting.absence_cutoff
#print axioms DSLTrans.Counting.Example.upper_budget
#print axioms DSLTrans.Counting.Example.old_bound_fails
#print axioms DSLTrans.Counting.site_bound
#print axioms DSLTrans.Absence.trace_sound
#print axioms DSLTrans.Absence.exclude
#print axioms DSLTrans.Absence.forbidden
#print axioms DSLTrans.Absence.loop
#print axioms DSLTrans.Absence.Enrollment.only_enrolled
#print axioms DSLTrans.Absence.inferred_bound
#print axioms DSLTrans.Absence.noSharing
#print axioms DSLTrans.Absence.ownerExclusion
#print axioms DSLTrans.Requirements.singleChild
#print axioms DSLTrans.Requirements.exactlyOne
#print axioms DSLTrans.Requirements.absent
#print axioms DSLTrans.Requirements.connected
#print axioms DSLTrans.Requirements.compileCorrect
#print axioms DSLTrans.Requirements.sharing
