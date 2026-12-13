import DSLTrans.Composition
import DSLTrans.Counterexample

/-! Concrete regressions for the executable checks. The worked example
combines a mandatory association, a binary producer and a unary reader. -/
namespace DSLTrans.Checks
open Example

def owner : Arc := ⟨7, false⟩
def required (n : Nat) : Schema :=
  { classes := [0,1]
    functional := [owner]
    need := fun c => if c = 0 then [⟨owner,n,[1]⟩] else [] }

def binary : Pattern :=
  { vars := [0,1], types := fun i => [i], links := [⟨0,1,owner⟩] }
def copied : Site := ⟨0,1,fun data => data[0]?.getD 0⟩
def makeX : Rule := { pat := binary, fresh := [copied] }
def prog : Program := [[Example.read 0],[makeX]]

theorem accepts : certifiedBound (required 1) prog one 2 = some 2 := by decide
theorem insufficient_depth : certifiedBound (required 1) prog one 1 = none := by decide
theorem rejects_nonfunctional : certifiedBound schema prog one 2 = none := by decide

def reverseRule : Rule :=
  { makeX with pat := {binary with links := [⟨1,0,owner.flip⟩]} }
theorem reverse : certifiedBound (required 1) [[Example.read 0],[reverseRule]] one 2 = some 2 := by decide

def twoParents := {required 2 with functional := []}
theorem count_two : certifiedBound twoParents [] one 2 = some 3 := by decide

def recursiveSchema : Schema :=
  { classes := [0], need := fun _ => [⟨owner,1,[0]⟩] }
theorem cycle : certifiedBound recursiveSchema [] one 5 = none := by decide

def otherBase := { base 0 with fresh := [⟨10,1,fun _ => 0⟩] }
theorem stable_ambiguity : checkProgram schema [[Example.read 0],[base 0,otherBase]] = true := by decide
theorem rejects_two_sites : checkProgram (required 1) [[Example.read 0],[makeX,otherBase]] = false := by decide
theorem rejects_number_collision : Slots.numbered [[base 0,base 0]] = false := by decide

theorem concrete_plan :
    (Slots.planFor prog [0,1,2] (fun i => if i = 0 then 0 else 1) 1) =
      [(0,[0,1]),(0,[0,2])] := by decide

theorem shared_type : Factoring.independent (fun _ => [0]) ⟨[0],[],[]⟩ ⟨[1],[],[]⟩ = false :=
  by decide

/-- Two disconnected variables really do require two distinct witnesses. -/
theorem one_cannot_serve_two (x : Obj) (b : Env) :
    ¬ Witness ⟨fun y => y = x,fun _ _ _ => False⟩
      {vars := [0,1],types := fun _ => [x.cls]} b := by
  rintro ⟨w,nd,ns,_⟩
  have a : w 0 = x := (ns 0 (by simp)).1
  have c : w 1 = x := (ns 1 (by simp)).1
  simp [a,c] at nd

/-- The example is non-vacuous and valid for all input sizes. The proof
builds the unique backward candidate and the traced output explicitly. -/
theorem owner_y : Universal (required 1) prog one alwaysY := by
  intro g v b m
  obtain ⟨live,ty⟩ := hit_one.mp m
  obtain ⟨ys,_,len,sub,edges⟩ := v.lower _ live ⟨owner,1,[1]⟩ (by simp [required,ty])
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp len
  have ly := sub (show y ∈ [y] by simp)
  have cy : g.cls y = 1 := by simpa using (edges y (by simp)).1
  have link : owner.has g (b 0) y := (edges y (by simp)).2
  have ne : b 0 ≠ y := by intro e; rw [e,cy] at ty; contradiction
  let u : Env := fun i => if i = 0 then b 0 else y
  have h : Hit binary g u := by
    constructor <;> simp [binary,u,live,ly,ty,cy,ne,link]
  let x := make binary g u copied
  have present : (run g [[makeX]]).node x :=
    emit_free (r := makeX) (f := copied) (by simp) h rfl (by simp [makeX])
  have fire : Fires (run g [[makeX]]) (Example.read 0) g b := by
    refine ⟨m,fun k hk => ?_⟩
    simp [Example.read] at hk
    subst k
    refine ⟨x, ⟨present,by simp [x,make,copied,key],by simp [x,make,binary,key,u],rfl⟩, ?_⟩
    intro z candidate
    obtain ⟨r, hr, w, hit, f, hf, rfl⟩ := origin candidate.1
    simp at hr
    subst r
    simp [makeX] at hf
    subst f
    have tr := candidate.2.2.1 0 (by simp [key])
    have cls := hit.typed 1 (by simp [makeX,binary])
    simp [make,makeX,binary] at cls tr
    have same : b 0 = w 0 := tr.resolve_right (by intro eq; rw [eq,cls] at ty; contradiction)
    have edge := (hit.edge ⟨0,1,owner⟩ (by simp [makeX,binary])).2.2
    change owner.has g (w 0) (w 1) at edge
    rw [← same] at edge
    have eq := v.functional owner (by simp [required]) _ live _
      (hit.live 1 (by simp [makeX,binary])) _ ly edge link
    simp [x,make,makeX,binary,u,eq,same,values]
  let f : Site := ⟨2,0,fun _ => 0⟩
  let z := make one g b f
  have out : (run g prog).node z :=
    Or.inr ⟨Example.read 0,by simp,b,fire,f,by simp [Example.read,f],rfl⟩
  refine ⟨fun _ => z, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [alwaysY, out,
    show z.cls = 0 from rfl,show z.origin = [b 0] from rfl]

theorem owner_optimized : ∀ g, Valid (required 1) g → g.nodes.length ≤ 2 →
    ∀ b, Hit one g b → one.vars.map b = List.range one.vars.length →
      Slots.InSlots (run g prog) alwaysY b (Slots.slot (Slots.planFor prog g.nodes g.cls)) :=
  (optimized_cutoff accepts (by decide) alwaysY).mp owner_y

def exampleInput : Graph :=
  ⟨[0,1],id,fun _ => 42,fun r x y => r = 7 ∧ x = 0 ∧ y = 1⟩

theorem actual_hit : Hit one exampleInput id := hit_one.mpr (by simp [exampleInput])

theorem actual_legal : Valid (required 1) exampleInput := by
  constructor
  · simp [exampleInput]
  · simp [exampleInput,required]
  · simp [required]
  · simp [required]
  · intro a ha x _ y _ z _ ey ez
    simp [required] at ha
    subst a
    simp [owner, Arc.has, exampleInput] at ey ez
    exact ey.2.trans ez.2.symm
  · intro x hx d hd
    simp [exampleInput] at hx
    rcases hx with rfl|rfl
    · simp [exampleInput,required] at hd
      subst d
      exact ⟨[1],by simp,rfl,by simp [exampleInput],by simp [exampleInput,owner,Arc.has]⟩
    · simp [exampleInput,required] at hd
  · simp [required]
  · simp [required]
  · exact ⟨fun _ => 0, by simp [required]⟩

theorem actual_output : Witness (run exampleInput prog) alwaysY id :=
  owner_y exampleInput actual_legal id actual_hit

/-- An unrelated ambiguous reader does not invalidate a positive proof
that uses only the first layer. -/
theorem local_despite_ambiguity : Universal schema (family 16) one
    {vars := [0],types := fun _ => [1],traces := [(0,0)]} := by
  apply Certificates.all_seeds
  intro cls val b m
  let g := Certificates.seed one b cls val
  have ins : base 0 ∈ (family 16).flatten := by
    simp only [family, List.flatten_cons,List.mem_append]
    exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_map.mpr
      ⟨0,List.mem_range.mpr (by decide),rfl⟩)))
  have live := emit_free (g := g) (f := ⟨0,1,fun _ => 0⟩)
    (project_free (s := schema) ins rfl) m rfl (by simp [base])
  apply Certificates.Proof.witness
  refine ⟨fun _ => seed 0 (b 0),by simp,?_,by simp,by simp [seed],rfl⟩
  intro i _
  exact ⟨live,by simp [seed]⟩

end DSLTrans.Checks
