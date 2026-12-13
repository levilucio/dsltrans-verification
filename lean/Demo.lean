import DSLTrans
open DSLTrans DSLTrans.Example DSLTrans.Checks

#eval coarse 2 2 1 1 1
#eval (instanceOf 16).nodes.length
#eval certifiedBound (finiteSchema 16) (family 16) one 1
#eval certifiedBound (required 1) prog one 2
#eval certifiedBound schema prog one 2
#eval Slots.planFor prog [0,1,2] (fun i => if i = 0 then 0 else 1) 1
#check exact_minimum
#check finite_twelve_fails
#check layer_deletion_fails
#check local_despite_ambiguity
#check optimized_cutoff
