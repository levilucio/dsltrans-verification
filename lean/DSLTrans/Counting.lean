import DSLTrans.Cutoff

/-!
# Counting distinct targets and forbidding positive patterns

Run with 'lake build DSLTrans.Counting'
from the repository's lean directory after 'lake build'.

A support is a closed list of source vertices. Any legal induced restriction
retaining that list preserves the chosen fact. The size estimate counts
overlapping supports separately, so it need not be tight.

Reading guide
* Start at the worked example at the end. Its result old_bound_fails
  shows why the old positive bound alone is insufficient.
* Read AtLeast and lift_count to see how to count a selected object once,
  even when it participates in many different complete matches.
* Read forbid and exact_cutoff to see how the two proof directions differ.
* Finally look at support_fire. A selected backward candidate survives
  by retaining its own producer. Any competitor in the smaller execution
  would also occur in the larger one by checked_stable. This last step
  is why we check the full transformation, including every earlier layer.

Use a declared post variable as root and well-scoped trace variables.
Every numeric threshold k is a fixed natural number. The bound is on the
size of a source graph. The proofs are independent of any SMT encoding.
For an upper bound or absence, ready checks the supplied dependency depth
on all rule patterns. As in the original theory, this is a sufficient test.
No result here assumes that a rule or its guard is inferred from English.
-/
namespace DSLTrans.Counting

def Support (s : Schema) (g : Graph) (n : Nat) (P : Graph → Prop) :=
  ∃ bag, Closed s g bag ∧ bag.length ≤ n ∧
    ∀ h : Graph, Sub h g → Sub {g with nodes := h.nodes} h → bag ⊆ h.nodes → P h

theorem Support.map {s g n m P} {Q : Graph → Prop} (a : Support s g n P) (le : n ≤ m)
    (f : ∀ h, Sub h g → P h → Q h) : Support s g m Q := by
  obtain ⟨xs,c,l,p⟩ := a
  exact ⟨xs,c,Nat.le_trans l le,fun h e i sub => f h e (p h e i sub)⟩

theorem Support.pair {s g n m P Q} (a : Support s g n P) (b : Support s g m Q) :
    Support s g (n+m) (fun h => P h ∧ Q h) := by
  obtain ⟨xs,c,l,p⟩ := a
  obtain ⟨ys,d,k,q⟩ := b
  refine ⟨xs ++ ys,c.join d,by simpa using Nat.add_le_add l k,?_⟩
  exact fun h e i sub => ⟨p h e i (fun _ hx => sub (List.mem_append_left _ hx)),
    q h e i (fun _ hy => sub (List.mem_append_right _ hy))⟩

theorem collect {α : Type} {s g n} (xs : List α) (P : α → Graph → Prop)
    (one : ∀ x ∈ xs, Support s g n (P x)) :
    Support s g (xs.length * n) (fun h => ∀ x ∈ xs, P x h) := by
  induction xs with
  | nil => exact ⟨[],by simp [Closed],by simp,by simp⟩
  | cons x xs ih =>
    have tail := ih (fun y hy => one y (by simp [hy]))
    exact ((one x (by simp)).pair tail).map (by simp [Nat.add_mul,Nat.add_comm])
      (by intro h _ t; simpa using t)

theorem support_hit {s g p b d} (v : Valid s g) (m : Hit p g b) (ok : depthOK s p d) :
    Support s g (cutoff s p d) (fun h => Hit p h b) := by
  obtain ⟨a,va,e,ma,le⟩ := small_input v m ok
  refine ⟨a.nodes,?_,le,?_⟩
  · intro x hx
    refine ⟨e.live hx,fun req hr => ?_⟩
    rw [← e.cls] at hr
    obtain ⟨ys,nd,len,sub,links⟩ := va.lower x hx req hr
    exact ⟨ys,nd,len,sub,fun y hy =>
      ⟨by rw [← e.cls]; exact (links y hy).1,e.link _ _ _ (links y hy).2⟩⟩
  · intro h inc induced keep
    apply m.down inc induced.link
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact keep (ma.live i hi)

/-- Check mandatory closure for the rule patterns as well as the pre-match. -/
def ready (s : Schema) (d : Nat) : Program → Bool
  | [] => true
  | l :: past => l.all (fun r => depthOK s r.pat d) && ready s d past

def ruleCost (s : Schema) (d prev : Nat) (r : Rule) :=
  cutoff s r.pat d + r.reads.length * prev

def budget (s : Schema) (d : Nat) : Program → Nat
  | [] => 0
  | l :: past =>
    let prev := budget s d past
    max prev (worst id (l.map (ruleCost s d prev)))

theorem support_fire {s g d past} {r : Rule} {b} (v : Valid s g) (ok : checkProgram s past)
    (depth : depthOK s r.pat d) (fire : Fires (run g past) r g b)
    (prev : ∀ x, (run g past).node x →
      Support s g (budget s d past) (fun h => (run h past).node x)) :
    Support s g (ruleCost s d (budget s d past) r)
      (fun h => Fires (run h past) r h b ∧
        ∀ ref x, Select (run g past) r g b ref x → Select (run h past) r h b ref x) := by
  let keep := fun k h => ∀ x, Candidate (run g past) r.pat g b k x →
    Candidate (run h past) r.pat h b k x
  have one : ∀ k ∈ r.reads, Support s g (budget s d past) (keep k) := by
    intro k hk
    obtain ⟨x,c,only⟩ := fire.2 k hk
    refine (prev x c.1).map (Nat.le_refl _) ?_
    intro h inc node y cy
    rw [only y cy]
    refine ⟨node,c.2.1,c.2.2.1,?_⟩
    unfold values; rw [inc.val]; exact c.2.2.2
  refine ((support_hit v fire.1 depth).pair (collect r.reads keep one)).map (Nat.le_refl _) ?_
  rintro h inc ⟨hit,retained⟩
  constructor
  · refine ⟨hit,?_⟩
    intro k hk
    obtain ⟨x,c,only⟩ := fire.2 k hk
    exact ⟨x,retained k hk x c,fun y cy => only y (cy.up inc (checked_stable ok v inc))⟩
  · intro ref x sel
    cases ref with
    | fresh f => simpa only [Select,make,values,inc.val] using sel
    | reuse k => exact ⟨sel.1,retained k sel.1 x sel.2⟩

/-- A target object or link can be reproduced by keeping its producer match
and recursively keeping the unique candidate of every backward read. -/
theorem fact_support {s g t d} (v : Valid s g) (ok : checkProgram s t) (dep : ready s d t) :
    (∀ x, (run g t).node x →
      Support s g (budget s d t) (fun h => (run h t).node x)) ∧
    (∀ n x y, (run g t).edge n x y →
      Support s g (budget s d t) (fun h => (run h t).edge n x y)) := by
  induction t with
  | nil => exact ⟨fun _ h => False.elim h,fun _ _ _ h => False.elim h⟩
  | cons l past ih =>
    rw [checkProgram,Bool.and_eq_true] at ok
    rw [ready,Bool.and_eq_true] at dep
    obtain ⟨ns,es⟩ := ih ok.2 dep.2
    have old : budget s d past ≤ budget s d (l :: past) := by
      rw [budget]; exact Nat.le_max_left _ _
    have new : ∀ r ∈ l, ruleCost s d (budget s d past) r ≤ budget s d (l :: past) := by
      intro r hr
      rw [budget]
      exact Nat.le_trans (worst_ge id (List.mem_map_of_mem (f := ruleCost s d (budget s d past)) hr)) (Nat.le_max_right _ _)
    constructor
    · rintro x (earlier|⟨r,hr,b,fire,f,hf,rfl⟩)
      · exact (ns x earlier).map old (fun _ _ h => Or.inl h)
      · have a := support_fire v ok.2 (List.all_eq_true.mp dep.1 r hr) fire ns
        exact a.map (new r hr) (fun h e z => Or.inr
          ⟨r,hr,b,z.1,f,hf,by simp [make,values,e.val]⟩)
    · rintro n x y (earlier|⟨r,hr,b,fire,edge,he,eq,sx,sy⟩)
      · exact (es n x y earlier).map old (fun _ _ h => Or.inl h)
      · have a := support_fire v ok.2 (List.all_eq_true.mp dep.1 r hr) fire ns
        exact a.map (new r hr) (fun h _ z => Or.inr
          ⟨r,hr,b,z.1,edge,he,eq,z.2 _ _ sx,z.2 _ _ sy⟩)

/-- The body of Witness with a particular assignment kept visible. -/
def Match (o : Output) (q : Post) (b : Env) (w : Nat → Obj) :=
  (q.vars.map w).Nodup ∧
  (∀ i ∈ q.vars, o.node (w i) ∧ (w i).cls ∈ q.types i) ∧
  (∀ e ∈ q.links, e.1 ∈ q.vars ∧ e.2.2 ∈ q.vars ∧ o.edge e.2.1 (w e.1) (w e.2.2)) ∧
  (∀ e ∈ q.traces, e.1 ∈ q.vars ∧ b e.2 ∈ (w e.1).origin) ∧
  q.guard ((q.vars.map w).map Obj.val) = true

theorem Match.lift {o o' q b w} (m : Match o q b w) (up : Grows o o') : Match o' q b w :=
  ⟨m.1,fun i hi => ⟨up.node (m.2.1 i hi).1,(m.2.1 i hi).2⟩,
    fun e he => ⟨(m.2.2.1 e he).1,(m.2.2.1 e he).2.1,up.edge (m.2.2.1 e he).2.2⟩,m.2.2.2⟩

def patternCost (s : Schema) (d : Nat) (t : Program) (q : Post) :=
  (q.vars.length + q.links.length) * budget s d t

theorem match_support {s g t d q b w} (v : Valid s g) (ok : checkProgram s t)
    (dep : ready s d t) (m : Match (run g t) q b w) :
    Support s g (patternCost s d t q) (fun h => Match (run h t) q b w) := by
  obtain ⟨nodes,edges⟩ := fact_support v ok dep
  have ns := collect q.vars (fun i h => (run h t).node (w i))
    (fun i hi => nodes _ (m.2.1 i hi).1)
  have es := collect q.links (fun e h => (run h t).edge e.2.1 (w e.1) (w e.2.2))
    (fun e he => edges _ _ _ (m.2.2.1 e he).2.2)
  refine (ns.pair es).map (by simp [patternCost,Nat.add_mul]) ?_
  rintro h _ ⟨n,e⟩
  exact ⟨m.1,fun i hi => ⟨n i hi,(m.2.1 i hi).2⟩,
    fun l hl => ⟨(m.2.2.1 l hl).1,(m.2.2.1 l hl).2.1,e l hl⟩,m.2.2.2⟩

/-- Count distinct objects at a designated post variable. Different objects
may share auxiliary nodes. Different witnesses of the same root count once. -/
def AtLeast (o : Output) (q : Post) (b : Env) (root k : Nat) : Prop :=
  ∃ xs : List Obj, xs.length = k ∧ xs.Nodup ∧
    ∀ x ∈ xs, root ∈ q.vars ∧ ∃ w, Match o q b w ∧ w root = x

theorem lift_count {o o' q b root k} (a : AtLeast o q b root k) (up : Grows o o') :
    AtLeast o' q b root k := by
  obtain ⟨xs,l,nd,each⟩ := a
  refine ⟨xs,l,nd,?_⟩
  intro x hx
  obtain ⟨hr,w,m,e⟩ := each x hx
  exact ⟨hr,w,m.lift up,e⟩

theorem count_support {s g t d q b root k} (v : Valid s g) (ok : checkProgram s t)
    (dep : ready s d t) (a : AtLeast (run g t) q b root k) :
    Support s g (k * patternCost s d t q) (fun h => AtLeast (run h t) q b root k) := by
  obtain ⟨xs,l,nd,each⟩ := a
  have pieces := collect (s := s) (g := g) (n := patternCost s d t q) xs
    (fun x h => root ∈ q.vars ∧ ∃ w, Match (run h t) q b w ∧ w root = x) (by
      intro x hx
      obtain ⟨hr,w,m,e⟩ := each x hx
      exact (match_support v ok dep m).map (Nat.le_refl _) (fun _ _ mm => ⟨hr,w,mm,e⟩))
  exact pieces.map (by simp [l]) (fun _ _ all => ⟨xs,l,nd,all⟩)

/-- An optional source condition, for example "no enrollment between these
two objects". It must survive taking induced restrictions. -/
structure Context where
  test : Graph → Env → Prop
  down : ∀ {g h b}, Sub h g → Sub {g with nodes := h.nodes} h → test g b → test h b

def anySource : Context := ⟨fun _ _ => True,fun _ _ _ => trivial⟩

def noExtension (p : Pattern) (agrees : Env → Env → Prop) : Context where
  test g b := ¬ ∃ c, Hit p g c ∧ agrees b c
  down e _ none := fun ⟨c,m,tie⟩ => none ⟨c,m.up e,tie⟩

def Contract (p : Pattern) (ctx : Context) (post : Graph → Env → Prop) (g : Graph) :=
  ∀ b, Hit p g b → ctx.test g b → post g b

def CompleteAt (s : Schema) (P : Graph → Prop) (n : Nat) :=
  (∀ g, Valid s g → P g) ↔ (∀ g, Valid s g → g.nodes.length ≤ n → P g)

/-- Counterexample reduction from bounded support of the bad facts. -/
theorem forbid {s p d n} (pre : depthOK s p d) (ctx : Context) (bad : Graph → Env → Prop)
    (small : ∀ g, Valid s g → ∀ b, bad g b → Support s g n (fun h => bad h b)) :
    CompleteAt s (Contract p ctx (fun g b => ¬ bad g b)) (cutoff s p d + n) := by
  refine ⟨fun all g v _ => all g v,?_⟩
  intro test g v b m cond violated
  obtain ⟨xs,c,l,keep⟩ := (support_hit v m pre).pair (small g v b violated)
  obtain ⟨h,vh,inc,ind,sub,le⟩ := restrict_valid v c
  obtain ⟨hit,bad'⟩ := keep h inc ind sub
  exact test h vh (Nat.le_trans le l) b hit (ctx.down inc ind cond) bad'

section
variable {s : Schema} {t : Program} {p : Pattern} {d : Nat}
variable (pre : depthOK s p d) (ok : checkProgram s t) (dep : ready s d t)
include pre ok

/-- Lower bounds use only the original pre-match cutoff. -/
theorem lower_cutoff (ctx : Context) (q : Post) (root k : Nat) :
    CompleteAt s (Contract p ctx (fun g b => AtLeast (run g t) q b root k)) (cutoff s p d) := by
  refine ⟨fun all g v _ => all g v,?_⟩
  intro test g v b m cond
  obtain ⟨xs,c,l,keep⟩ := support_hit v m pre
  obtain ⟨h,vh,inc,ind,sub,le⟩ := restrict_valid v c
  exact lift_count (test h vh (Nat.le_trans le l) b (keep h inc ind sub)
    (ctx.down inc ind cond)) (checked_stable ok v inc)

include dep

/-- No positive witness of any shape is permitted. -/
theorem absence_cutoff (ctx : Context) (q : Post) :
    CompleteAt s (Contract p ctx (fun g b => ¬ Witness (run g t) q b))
      (cutoff s p d + patternCost s d t q) := by
  apply forbid pre ctx
  rintro g v b ⟨w,m⟩
  exact (match_support (w := w) v ok dep m).map (Nat.le_refl _) (fun _ _ h => ⟨w,h⟩)

/-- At most k distinct qualifying objects. -/
theorem upper_cutoff (ctx : Context) (q : Post) (root k : Nat) :
    CompleteAt s (Contract p ctx (fun g b => ¬ AtLeast (run g t) q b root (k+1)))
      (cutoff s p d + (k+1) * patternCost s d t q) :=
  forbid pre ctx _ (fun _ v _ h => count_support v ok dep h)

def Exactly (o : Output) (q : Post) (b : Env) (root k : Nat) :=
  AtLeast o q b root k ∧ ¬ AtLeast o q b root (k+1)

theorem exact_cutoff (ctx : Context) (q : Post) (root k : Nat) :
    CompleteAt s (Contract p ctx (fun g b => Exactly (run g t) q b root k))
      (cutoff s p d + (k+1) * patternCost s d t q) := by
  refine ⟨fun all g v _ => all g v,?_⟩
  intro test g v b m cond
  constructor
  · exact (lower_cutoff pre ok ctx q root k).mpr
      (fun h vh le a hit c => (test h vh (Nat.le_trans le (Nat.le_add_right _ _)) a hit c).1)
      g v b m cond
  · exact (upper_cutoff pre ok dep ctx q root k).mpr
      (fun h vh le a hit c => (test h vh le a hit c).2) g v b m cond

end
end DSLTrans.Counting

/-! ## Worked example

A creates a connector. Every A,B pair creates an additional connector.
The pre-pattern needs only A. There are no mandatory neighbours and no
backward reads. The ordinary positive cutoff is 1. The minimum violation
of uniqueness has size 2. The generic counting cutoff gives 5.
-/
namespace DSLTrans.Counting.Example

def schema : Schema := { classes := [0,1], need := fun _ => [] }
def a : Pattern := { vars := [0], types := fun _ => [0] }
def ab : Pattern := { vars := [0,1], types := fun i => [i] }
def site (j : Nat) : Site := { id := j, cls := 0 }
def first : Rule := { pat := a, fresh := [site 0] }
def more : Rule := { pat := ab, fresh := [site 1] }
def prog : Program := [[first,more]]
def traced : Post := { vars := [0], types := fun _ => [0], traces := [(0,0)] }

def uniqueConnector := Contract a anySource
  (fun g b => ¬ AtLeast (run g prog) traced b 0 2)

theorem positive_budget : certifiedBound schema prog a 1 = some 1 := by decide

theorem upper_budget : CompleteAt schema uniqueConnector 5 :=
  upper_cutoff (s := schema) (t := prog) (p := a) (d := 1)
    (by decide) (by decide) (by decide) anySource traced 0 1

private theorem traced_node {g b x}
    (m : ∃ w, Match (run g prog) traced b w ∧ w 0 = x) :
    (run g prog).node x ∧ b 0 ∈ x.origin := by
  obtain ⟨w,ok,rfl⟩ := m
  exact ⟨(ok.2.1 0 (by simp [traced])).1,
    (ok.2.2.2.1 (0,0) (by simp [traced])).2⟩

theorem too_small (g : Graph) (le : g.nodes.length ≤ 1) : uniqueConnector g := by
  rintro b hit _ ⟨xs,len,nd,each⟩
  have one : ∀ x ∈ xs, x = make a g b (site 0) := by
    intro x hx
    obtain ⟨node,tr⟩ := traced_node (each x hx).2
    obtain ⟨r,hr,u,hm,f,hf,rfl⟩ := origin node
    simp [prog] at hr
    rcases hr with rfl|rfl
    · simp [first] at hf
      subst f
      simp [make,first,a] at tr
      simp [make,first,a,site,tr]
    · have sub : more.pat.vars.map u ⊆ g.nodes := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        exact hm.live i hi
      have impossible := size_subset hm.inj sub
      simp [more,ab] at impossible
      omega
  cases xs with
  | nil => simp at len
  | cons x tail =>
    cases tail with
    | nil => simp at len
    | cons y ys =>
      have eq := (one x (by simp)).trans (one y (by simp)).symm
      exact (List.nodup_cons.mp nd).1 (by simp [eq])

def two : Graph := ⟨[0,1],id,fun _ => 0,fun _ _ _ => False⟩

theorem legal : Valid schema two := by
  constructor
  · simp [two]
  · simp [schema,two]
  · simp [schema]
  · simp [schema]
  · simp [schema,Functional]
  · simp [schema]
  · simp [schema]
  · simp [schema]
  · exact ⟨fun _ => 0, by simp [schema]⟩

theorem duplicate : ¬ uniqueConnector two := by
  have m : Hit a two id := by constructor <;> simp [a,two]
  have n : Hit ab two id := by constructor <;> simp [ab,two]
  let x := make a two id (site 0)
  let y := make ab two id (site 1)
  have nx : (run two prog).node x :=
    emit_free (r := first) (f := site 0) (by simp [prog]) m rfl (by simp [first])
  have ny : (run two prog).node y :=
    emit_free (r := more) (f := site 1) (by simp [prog]) n rfl (by simp [more])
  intro pass
  apply pass id m trivial
  refine ⟨[x,y],rfl,by simp [x,y,make,site],?_⟩
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact ⟨by simp [traced],fun _ => x,
      by simp [Match,traced,nx,show x.cls = 0 from rfl,show x.origin = [0] from rfl],rfl⟩
  · exact ⟨by simp [traced],fun _ => y,
      by simp [Match,traced,ny,show y.cls = 0 from rfl,show y.origin = [0,1] from rfl],rfl⟩

theorem old_bound_fails : ¬ CompleteAt schema uniqueConnector 1 :=
  fun eq => duplicate (eq.mpr (fun g _ le => too_small g le) two legal)

end DSLTrans.Counting.Example
