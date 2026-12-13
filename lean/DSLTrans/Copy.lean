import DSLTrans.Keys

/-! Side condition for normalizing an idempotent attribute write to an
immutable consistency test. Local data may be a code for a record, and
'field' the projection for a particular source attribute. -/
namespace DSLTrans

/-- A trace from the reader's source variable i must have been produced by
the unique type-compatible variable j of this producer. -/
theorem copy_origin {g p b k r u i j}
    (binds : Binds g p b k r u) (read : i ∈ k.vars)
    (one : options r.pat (p.types i) = [j]) : u j = b i := by
  obtain ⟨z,hz,eq⟩ := binds.keyed i read
  rw [one,List.mem_singleton] at hz
  subst z
  exact eq

def copiesFrom (p : Pattern) (k : Key) (r : Rule) (i j : Nat) : Bool :=
  k.vars.contains i && options r.pat (p.types i) == [j]

/-- Every applicable site must also initialize the field from the specified
variable. This is a local equation on the creator, not an assumption that
backward resolution is stable. -/
theorem repeat_copy {g p b k r u i j f}
    (binds : Binds g p b k r u) (checked : copiesFrom p k r i j)
    (field view : Nat → Nat)
    (creator : view (make r.pat g u f).val = field (g.val (u j))) :
    view (make r.pat g u f).val = field (g.val (b i)) := by
  simp [copiesFrom] at checked
  rw [creator,copy_origin binds checked.1 checked.2]

/-- A check on *all* potential producers ensures that no otherwise
applicable candidate is filtered out by the repeated copy. -/
theorem repeat_neutral {t g p b} {k : Key} {i : Nat} (field view : Nat → Nat)
    (m : Hit p g b) (well : ∀ a ∈ k.vars, a ∈ p.vars)
    (checked : ∀ r f, (r,f) ∈ sites t p k → ∃ j, copiesFrom p k r i j ∧
      ∀ u, Hit r.pat g u → view (make r.pat g u f).val = field (g.val (u j))) :
    (fun x => Candidate (run g t) p g b k x ∧ view x.val = field (g.val (b i))) =
      Candidate (run g t) p g b k := by
  funext x
  apply propext
  refine ⟨And.left,fun cand => ⟨cand,?_⟩⟩
  obtain ⟨r,f,u,site,binding,rfl⟩ := candidate_site m well cand
  obtain ⟨j,ok,creator⟩ := checked r f site
  exact repeat_copy binding ok field view (creator _ binding.hit)

end DSLTrans
