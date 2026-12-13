import DSLTrans.Keys

namespace DSLTrans

theorem Candidate.up {a c p g h b k x} (cand : Candidate a p g b k x)
    (e : Sub g h) (inc : Grows a c) : Candidate c p h b k x := by
  refine ⟨inc.node cand.1, cand.2.1, cand.2.2.1, ?_⟩
  unfold values; rw [← e.val]; exact cand.2.2.2

private theorem fixed_lookup {s t g p b k x y} (v : Valid s g)
    (m : Hit p g b) (well : ∀ i ∈ k.vars, i ∈ p.vars)
    (ok : byKey s p k (sites t p k))
    (a : Candidate (run g t) p g b k x) (c : Candidate (run g t) p g b k y) :
    x = y := by
  obtain ⟨r,f,u,h1,d1,rfl⟩ := candidate_site m well a
  obtain ⟨r',f',u',h2,d2,rfl⟩ := candidate_site m well c
  unfold byKey at ok
  split at ok
  · rename_i r0 f0 eq
    rw [eq] at h1 h2
    simp at h1 h2
    obtain ⟨rfl,rfl⟩ := h1
    obtain ⟨rfl,rfl⟩ := h2
    simp only [make, values, determined_unique v d1 d2 ok]
  · contradiction

/-- All competing unary producers are still present on the smaller input.
No uniqueness assumption is made about their union. -/
private theorem unary_back {s t g h p b k x} (e : Sub g h) (m : Hit p g b)
    (well : ∀ i ∈ k.vars, i ∈ p.vars) (ne : k.vars ≠ [])
    (ok : (sites t p k).all (fun rf => unary rf.1))
    (a : Candidate (run h t) p h b k x) :
    Candidate (run g (project s t)) p g b k x := by
  obtain ⟨r,f,u,h1,d1,rfl⟩ := candidate_site (m.up e) well a
  have check := List.all_eq_true.mp ok _ h1
  simp [unary] at check
  obtain ⟨⟨len,empty⟩,free⟩ := check
  have mem := (List.mem_filter.mp h1).1
  obtain ⟨r',hr,hf⟩ := List.mem_flatMap.mp mem
  obtain ⟨f',hf,eq⟩ := List.mem_map.mp hf
  cases eq
  have small : Hit r.pat g u := by
    refine ⟨d1.hit.inj, ?_, ?_, by simp [empty], ?_⟩
    · intro j hj
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil k.vars ne
      obtain ⟨z,hz,eq⟩ := d1.keyed i hi
      have hm := (List.mem_filter.mp hz).1
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp len
      simp [hw] at hj hm
      rw [hj, ← hm, eq]
      exact m.live i (well i hi)
    · rw [e.cls]; exact d1.hit.typed
    · unfold values; rw [e.val]; exact d1.hit.guard
  refine ⟨?_, a.2.1, a.2.2.1, ?_⟩
  · have out := emit_free (project_free (s := s) hr free) small free hf
    simpa only [make, values, e.val] using out
  · unfold values; rw [e.val]; exact a.2.2.2

theorem lookup_preserved {s t g h p b k} (v : Valid s h) (e : Sub g h)
    (m : Hit p g b) (inc : Grows (run g (project s t)) (run h t))
    (ok : checkKey s t p k)
    (u : Unique (Candidate (run g (project s t)) p g b k)) :
    Unique (Candidate (run h t) p h b k) := by
  obtain ⟨x,c,only⟩ := u
  have big := c.up e inc
  refine ⟨x,big,fun y cy => ?_⟩
  simp only [checkKey, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, List.contains_iff] at ok
  obtain ⟨⟨ne,well⟩,key|un⟩ := ok
  · exact fixed_lookup v (m.up e) well key cy big
  · exact only y (unary_back e m well ne (List.all_eq_true.mpr un) cy)

theorem Select.up {a c r g h b ref x} (sel : Select a r g b ref x)
    (e : Sub g h) (inc : Grows a c) : Select c r h b ref x := by
  cases ref with
  | fresh f => simpa only [Select, make, values, e.val] using sel
  | reuse k => exact ⟨sel.1, sel.2.up e inc⟩

/-- The subprogram is checked against every site in the full prefix. -/
theorem projection {s g h} (v : Valid s h) (e : Sub g h) (t : Program) :
    Grows (run g (project s t)) (run h t) := by
  induction t with
  | nil => exact ⟨id,id⟩
  | cons l t ih =>
    have fire : ∀ r ∈ l.filter (checkRule s t), ∀ b,
        Fires (run g (project s t)) r g b → Fires (run h t) r h b := by
      intro r hr b hf
      exact ⟨hf.1.up e, fun k hk => lookup_preserved v e hf.1 ih
        (List.all_eq_true.mp (List.mem_filter.mp hr).2 k hk) (hf.2 k hk)⟩
    constructor
    · intro x hx
      rcases hx with old|⟨r, hr, b, fired, f, hf, rfl⟩
      · exact Or.inl (ih.node old)
      · exact Or.inr ⟨r,(List.mem_filter.mp hr).1,b,fire r hr b fired,f,hf,by simp [make, values, e.val]⟩
    · intro n x y hx
      rcases hx with old|⟨r,hr,b,fired,l',hl,rel,sx,sy⟩
      · exact Or.inl (ih.edge old)
      · exact Or.inr ⟨r,(List.mem_filter.mp hr).1,b,fire r hr b fired,
          l',hl,rel,sx.up e ih,sy.up e ih⟩

theorem checked_stable {s g h t} (ok : checkProgram s t) (v : Valid s h)
    (e : Sub g h) : Grows (run g t) (run h t) := by
  simpa only [project_id ok] using projection v e t

end DSLTrans
