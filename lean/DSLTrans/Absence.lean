import DSLTrans.CountKeys

/-!
Absence by necessary source facts. Trace information may cross a target
edge only if *every* possible emitter justifies that step. This works even
when a backward lookup is unstable. We use only facts of actual firings.
-/
namespace DSLTrans.Absence
open Counting

/-- All origins in the indicated source types must come from a single
column at each producer of an eligible endpoint. -/
def single (t : Program) (xs cs : Types) : Bool :=
  t.flatten.all fun r => r.fresh.all fun f =>
    !(xs.contains f.cls) || decide ((options r.pat cs).length ≤ 1)

private theorem column {p : Pattern} {g u z cs} (m : Hit p g u)
    (hz : z ∈ p.vars.map u) (ht : g.cls z ∈ cs) :
    ∃ j ∈ options p cs, u j = z := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact ⟨j,List.mem_filter.mpr ⟨hj,List.any_eq_true.mpr
    ⟨_,m.typed j hj,by simpa using ht⟩⟩,rfl⟩

private theorem same {xs : List Nat} {i j} (hi : i ∈ xs) (hj : j ∈ xs)
    (h : xs.length ≤ 1) : i = j := by
  cases xs with
  | nil => simp at hi
  | cons a xs =>
    cases xs with
    | nil => simp at hi hj; exact hi.trans hj.symm
    | cons => simp at h

theorem single_origin {t g x xs cs i j} (ok : single t xs cs)
    (live : (run g t).node x) (typ : x.cls ∈ xs)
    (a : i ∈ x.origin) (b : j ∈ x.origin) (c : g.cls i ∈ cs) (d : g.cls j ∈ cs) :
    i = j := by
  obtain ⟨r,hr,u,h,f,hf,rfl⟩ := origin live
  obtain ⟨i',hi,rfl⟩ := column h a c
  obtain ⟨j',hj,rfl⟩ := column h b d
  have le := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) f hf
  change f.cls ∈ xs at typ
  simp [typ] at le
  exact congrArg u (same hi hj le)

/-- The endpoint we trace *to* must be fresh. For a reused starting
endpoint, a correctly typed read and single origin identify the same ID. -/
def carries (t : Program) (xs cs : Types) (p : Pattern) : Ref → Ref → Bool
  | .fresh _, .fresh _ => true
  | .reuse k, .fresh _ =>
      !(k.types.any fun c => xs.contains c) ||
      (single t xs cs && k.vars.any fun j =>
        p.vars.contains j && (p.types j).all fun c => cs.contains c)
  | _, .reuse _ => false

private theorem transfer {t g x y xs cs a r u i left right}
    (ok : carries t xs cs r.pat left right) (m : Hit r.pat g u)
    (live : (run g t).node x) (typ : x.cls ∈ xs)
    (tr : i ∈ x.origin) (ht : g.cls i ∈ cs)
    (l : Select a r g u left x) (h : Select a r g u right y) :
    i ∈ y.origin := by
  cases right with
  | reuse => cases left <;> simp [carries] at ok
  | fresh f =>
    obtain ⟨_,rfl⟩ := h
    cases left with
    | fresh => obtain ⟨_,rfl⟩ := l; exact tr
    | reuse k =>
      have hit : (k.types.any fun c => xs.contains c) = true :=
        List.any_eq_true.mpr ⟨_,l.2.2.1,by simpa using typ⟩
      simp only [carries, hit, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        List.any_eq_true, List.all_eq_true, List.contains_iff] at ok
      obtain ⟨one,j,hj,hv,sub⟩ := ok
      have eq := single_origin one live typ tr (l.2.2.2.1 j hj) ht (sub _ (m.typed j hv))
      exact List.mem_map.mpr ⟨j,hv,eq.symm⟩

def passes (t : Program) (xs cs : Types) (rel : Nat) (rev : Bool) :=
  t.flatten.all fun r => r.edges.all fun e =>
    e.rel != rel || (if rev then carries t xs cs r.pat e.dst e.src
                     else carries t xs cs r.pat e.src e.dst)

private theorem travel {t g x y xs cs rel rev i} (ok : passes t xs cs rel rev)
    (live : (run g t).node x) (typ : x.cls ∈ xs)
    (tr : i ∈ x.origin) (ht : g.cls i ∈ cs)
    {past : Program} (sub : past.flatten ⊆ t.flatten)
    (edge : (run g past).edge rel (if rev then y else x) (if rev then x else y)) :
    i ∈ y.origin := by
  induction past with
  | nil => exact False.elim edge
  | cons layer past ih =>
    rcases edge with old|⟨r,hr,u,fire,e,he,eq,l,h⟩
    · exact ih (fun _ mem => sub (by simp [mem])) old
    have test := List.all_eq_true.mp (List.all_eq_true.mp ok r (sub (by simp [hr]))) e he
    cases rev <;> simp [eq] at test l h
    · exact transfer test fire.1 live typ tr ht l h
    · exact transfer test fire.1 live typ tr ht h l

/-- A proof tree of trace facts about a putative post-match. -/
inductive Trace (t : Program) (p : Pattern) (q : Post) (i : Nat) : Nat → Prop
  | direct {x} (h : (x,i) ∈ q.traces) : Trace t p q i x
  | along {x y n rev} (prev : Trace t p q i x)
      (edge : ((if rev then y else x),n,(if rev then x else y)) ∈ q.links)
      (ok : passes t (q.types x) (p.types i) n rev) : Trace t p q i y

theorem trace_sound {t p q i x b g w} (m : Hit p g b) (hi : i ∈ p.vars)
    (post : Match (run g t) q b w) (proof : Trace t p q i x) : b i ∈ (w x).origin := by
  induction proof with
  | direct h => exact (post.2.2.2.1 _ h).2
  | @along x y n rev prev edge ok ih =>
    obtain ⟨a,d,live⟩ := post.2.2.1 _ edge
    have hx : x ∈ q.vars := by cases rev <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
    have node := post.2.1 x hx
    apply travel ok node.1 node.2 ih (m.typed i hi) (past := t) (fun _ h => h)
    cases rev <;> exact live

/-- The selected output object must come from a site accounting for all
its direct and inferred origins. An empty list of sites is also decisive. -/
theorem exclude {g p b t q x} {is : List Nat} (m : Hit p g b)
    (hx : x ∈ q.vars) (key : ∀ i ∈ is, i ∈ p.vars ∧ Trace t p q i x)
    (reject : ∀ r f, (r,f) ∈ sites t p ⟨is,q.types x,fun _ _ => true⟩ →
      ∀ u, Binds g p b ⟨is,q.types x,fun _ _ => true⟩ r u → False) :
    ¬ Witness (run g t) q b := by
  rintro ⟨w,post⟩
  have node := post.2.1 x hx
  have cand : Candidate (run g t) p g b ⟨is,q.types x,fun _ _ => true⟩ (w x) :=
    ⟨node.1,node.2,fun i hi => trace_sound m (key i hi).1 post (key i hi).2,rfl⟩
  obtain ⟨r,f,u,h,e,_⟩ := candidate_site m (fun i hi => (key i hi).1) cand
  exact reject r f h u e

private theorem fixed {g p b k r u i j} (h : Binds g p b k r u)
    (hi : i ∈ k.vars) (o : options r.pat (p.types i) = [j]) : u j = b i := by
  obtain ⟨x,hx,e⟩ := h.keyed i hi
  simp [o] at hx
  exact hx ▸ e

def requires (p : Pattern) (i j : Nat) (a : Arc) (r : Rule) :=
  r.pat.links.any fun l => l.arc == a &&
    options r.pat (p.types i) == [l.src] && options r.pat (p.types j) == [l.dst]

theorem forbidden {t g p b q x i j} {a : Arc} (m : Hit p g b) (hx : x ∈ q.vars)
    (hi : i ∈ p.vars) (hj : j ∈ p.vars) (ti : Trace t p q i x) (tj : Trace t p q j x)
    (no : ¬ a.has g (b i) (b j))
    (ok : (sites t p ⟨[i,j],q.types x,fun _ _ => true⟩).all fun rf => requires p i j a rf.1) :
    ¬ Witness (run g t) q b := by
  apply exclude m hx (is := [i,j])
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ⟨hi,ti⟩
    · exact ⟨hj,tj⟩
  intro r f hr u h
  have test := List.all_eq_true.mp ok (r,f) hr
  simp only [requires,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨l,hl,⟨eq,left⟩,right⟩ := test
  apply no
  rw [← fixed h (i := i) (by simp) left, ← fixed h (i := j) (by simp) right, ← eq]
  exact (h.hit.edge l hl).2.2

private theorem distinct {xs : List Nat} {u : Env} (nd : (xs.map u).Nodup)
    {i j} (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) : u i ≠ u j := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hi with rfl|hi2 <;> rcases List.mem_cons.mp hj with rfl|hj2
    · exact False.elim (ne rfl)
    · exact fun eq => nd.1 (List.mem_map.mpr ⟨_,hj2,eq.symm⟩)
    · exact fun eq => nd.1 (List.mem_map.mpr ⟨_,hi2,eq⟩)
    · exact ih nd.2 hi2 hj2

/-- Two functional ends of one source object coincide in the pre-match,
but a producer needs distinct endpoints. -/
def splits (p : Pattern) (i : Nat) (a d : Arc) (r : Rule) :=
  r.pat.links.any fun l => r.pat.links.any fun k =>
    l.arc == a && k.arc == d && options r.pat (p.types i) == [l.src] &&
    l.src == k.src && l.dst != k.dst

theorem loop {s g p b t q x i z} {a d : Arc} (v : Valid s g) (m : Hit p g b)
    (hx : x ∈ q.vars) (hi : i ∈ p.vars) (hz : z ∈ g.nodes) (ti : Trace t p q i x)
    (fa : a ∈ s.functional) (fd : d ∈ s.functional)
    (la : a.has g (b i) z) (ld : d.has g (b i) z)
    (ok : (sites t p ⟨[i],q.types x,fun _ _ => true⟩).all fun rf => splits p i a d rf.1) :
    ¬ Witness (run g t) q b := by
  apply exclude m hx (is := [i])
  · simpa using And.intro hi ti
  intro r f hr u h
  have test := List.all_eq_true.mp ok (r,f) hr
  simp only [splits,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at test
  obtain ⟨l,hl,k,hk,⟨⟨⟨ea,ed⟩,o⟩,sameSrc⟩,ne⟩ := test
  obtain ⟨_,yl,al⟩ := h.hit.edge l hl
  obtain ⟨_,yk,dk⟩ := h.hit.edge k hk
  have eq := fixed h (i := i) (by simp) o
  rw [ea,eq] at al
  rw [ed,← sameSrc,eq] at dk
  have first := v.functional a fa _ (m.live i hi) _ (h.hit.live _ yl) _ hz al la
  have second := v.functional d fd _ (m.live i hi) _ (h.hit.live _ yk) _ hz dk ld
  exact distinct h.hit.inj yl yk ne (first.trans second.symm)

/-- A witness sharing a target between two distinct pre-variables
contradicts the one compatible origin column test. -/
theorem noSharing {t g p b q i j x} (m : Hit p g b)
    (hx : x ∈ q.vars) (hi : i ∈ p.vars) (hj : j ∈ p.vars) (ne : i ≠ j)
    (sameTypes : p.types i = p.types j)
    (ti : Trace t p q i x) (tj : Trace t p q j x)
    (ok : single t (q.types x) (p.types i)) : ¬ Witness (run g t) q b := by
  rintro ⟨w,post⟩
  have pm : Match (run g t) q b w := post
  obtain ⟨live,typ⟩ := pm.2.1 x hx
  exact distinct m.inj hi hj ne (single_origin ok live typ
    (trace_sound m hi pm ti) (trace_sound m hj pm tj)
    (m.typed i hi) (sameTypes.symm ▸ m.typed j hj))

/-- Each eligible producer must link the traced endpoints to the same owner.
The owner itself need not have an explicit trace in the property. -/
def needsOwner (p : Pattern) (i j : Nat) (a d : Arc) (r : Rule) :=
  r.pat.links.any fun l => r.pat.links.any fun k =>
    l.arc == a && k.arc == d && l.src == k.src &&
    options r.pat (p.types i) == [l.dst] && options r.pat (p.types j) == [k.dst]

theorem ownerExclusion {s g p b t q x i j z} {a d : Arc}
    (v : Valid s g) (m : Hit p g b) (hx : x ∈ q.vars)
    (hi : i ∈ p.vars) (hj : j ∈ p.vars) (hz : z ∈ g.nodes)
    (ti : Trace t p q i x) (tj : Trace t p q j x)
    (fa : a.flip ∈ s.functional) (owns : a.has g z (b i)) (no : ¬ d.has g z (b j))
    (ok : (sites t p ⟨[i,j],q.types x,fun _ _ => true⟩).all fun rf =>
      needsOwner p i j a d rf.1) : ¬ Witness (run g t) q b := by
  apply exclude m hx (is := [i,j])
  · intro y hy
    simp at hy
    rcases hy with rfl|rfl
    · exact ⟨hi,ti⟩
    · exact ⟨hj,tj⟩
  intro r f hr u h
  have test := List.all_eq_true.mp ok (r,f) hr
  simp only [needsOwner,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨l,hl,k,hk,⟨⟨⟨ea,ed⟩,sameSrc⟩,left⟩,right⟩ := test
  obtain ⟨xl,_,al⟩ := h.hit.edge l hl
  obtain ⟨_,_,dk⟩ := h.hit.edge k hk
  rw [ea, fixed h (i := i) (by simp) left] at al
  have eq := v.functional a.flip fa _ (m.live i hi) _ (h.hit.live _ xl) _ hz
    (Arc.flip_has al) (Arc.flip_has owns)
  rw [ed, ← sameSrc, eq, fixed h (i := j) (by simp) right] at dk
  exact no dk

/-- A trace inferred for every witness can strengthen the input of the
creation-site test without changing the property under investigation. -/
theorem inferred_bound {s t g p b q root n} {extra : List (Nat × Nat)}
    (v : Valid s g) (m : Hit p g b)
    (derived : ∀ e ∈ extra, e.1 ∈ q.vars ∧ e.2 ∈ p.vars ∧ Trace t p q e.2 e.1)
    (ok : capOK s t p {q with traces := q.traces ++ extra} root n) :
    ¬ AtLeast (run g t) q b root (n+1) := by
  rintro ⟨xs,len,nd,each⟩
  apply site_bound v m ok
  refine ⟨xs,len,nd,?_⟩
  intro x hx
  obtain ⟨mem,w,post,eq⟩ := each x hx
  refine ⟨mem,w,⟨post.1,post.2.1,post.2.2.1,?_,post.2.2.2.2⟩,eq⟩
  intro e he
  rcases List.mem_append.mp he with old|new
  · exact post.2.2.2.1 e old
  obtain ⟨target,source,tr⟩ := derived e new
  exact ⟨target,trace_sound m source post tr⟩

end DSLTrans.Absence

/-! A minimal enrollment example. IDs 0 and 1 denote student and course.
Grant 2 has no declared origin in the postcondition. Recover both via
the account and resource, in opposite edge directions. -/
namespace DSLTrans.Absence.Enrollment

def pair : Pattern := { vars := [0,1], types := fun i => [i] }
def enrolled : Arc := { rel := 7 }
def lookup (i : Nat) : Key := { vars := [i], types := [i] }
def create (i : Nat) : Site := { id := i, cls := i }

def grant : Rule :=
  { pat := { pair with links := [⟨0,1,enrolled⟩] }
    reads := [lookup 0,lookup 1], fresh := [create 2]
    edges := [⟨.fresh (create 2),3,.reuse (lookup 0)⟩,
              ⟨.reuse (lookup 1),4,.fresh (create 2)⟩] }

def base (i : Nat) : Rule :=
  { pat := { pair with vars := [i] }, fresh := [create i] }
def prog : Program := [[grant],[base 0,base 1]]

def access : Post :=
  { vars := [0,1,2], types := fun i => [i]
    traces := [(0,0),(1,1)], links := [(2,3,0),(1,4,2)] }

theorem only_enrolled {g b} (m : Hit pair g b) (no : ¬ enrolled.has g (b 0) (b 1)) :
    ¬ Witness (run g prog) access b := by
  have student : Trace prog pair access 0 2 :=
    .along (x := 0) (n := 3) (rev := true) (.direct (by decide)) (by decide) (by decide)
  have course : Trace prog pair access 1 2 :=
    .along (x := 1) (n := 4) (rev := false) (.direct (by decide)) (by decide) (by decide)
  exact forbidden m (by decide) (by decide) (by decide) student course no (by decide)

-- Deleting the enrollment check invalidates the static certificate.
example : requires pair 0 1 enrolled { grant with pat := pair } = false := by decide

end DSLTrans.Absence.Enrollment
