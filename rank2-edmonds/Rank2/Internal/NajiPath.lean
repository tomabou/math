import Rank2.Internal.NajiPair

/-! Smoothing a path with two consecutive degree-two vertices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v w a b t : V} {S T : Set V}

structure ShortPath (E : V → V → Prop) (a v w b : V) : Prop where
  L : Two E v a w
  R : Two E w v b

theorem ShortPath.rev (h : ShortPath E a v w b) : ShortPath E b w v a :=
  ⟨h.R.rev,h.L.rev⟩

theorem ShortPath.distinct (h : ShortPath E a v w b) (p : Prime E) : a ≠ b := by
  intro eq
  subst b
  apply p.twin (p.ne h.L.right)
  intro i hiv hiw
  exact ⟨fun e => (h.L.only _ e).elim (fun e => e.symm ▸ h.R.right) (fun e => (hiw e).elim),
    fun e => (h.R.only _ e).elim (fun e => (hiv e).elim) (fun e => e.symm ▸ h.L.left)⟩

theorem ShortPath.smooth (h : ShortPath E a v w b) (p : Prime E) :
    ∀ i, i ≠ v → (flip E v w i ↔ i = a ∨ i = b) := by
  intro i hi
  by_cases ha : i = a
  · subst i
    simp [flip,h.L.right,h.L.left,h.L.diff.symm,h.R.excl hi (h.distinct p)]
  by_cases hw : i = w
  · subst i
    simp [flip,p.irref,h.L.diff.symm,(p.ne h.R.right)]
  rw [show flip E v w i ↔ E w i from by simp [flip,h.L.excl ha hw]]
  exact ⟨fun e => Or.inr ((h.R.only _ e).resolve_left hi),fun he => (he.resolve_left ha).symm ▸ h.R.right⟩

theorem ShortPath.insert (h : ShortPath E a v w b) (p : Prime E)
    (s : Split (flip E v) v S T) (hw : w ∈ S) : a ∈ T ∧ b ∈ T := by
  have := p.finite
  have hr := s.rev (p.flip v)
  have ha := (p.ne h.L.left).symm
  have hb := h.R.diff.symm
  by_contra! hn
  have bad : a ∈ S ∨ b ∈ S := by
    have := s.exhaust a ha
    have := s.exhaust b hb
    tauto
  let D := Insert.insert v S
  have compl : Dᶜ = T := by
    ext i
    simp only [D,mem_compl_iff,mem_insert_iff,not_or]
    exact ⟨fun hh => (s.exhaust i hh.1).resolve_left hh.2,hr.only⟩
  apply p.no_split (S := D)
    (s.left.trans (ncard_le_ncard (subset_insert _ _)))
    (by have := ncard_compl_add_ncard D; rw [compl] at this; have := s.right; omega)
  rw [compl]
  obtain ⟨x,y,r⟩ := s.rect.factor
  let u := fun i => (i = v ∧ a ∈ T ∧ x w) ∨ (i = w ∧ b ∈ T ∧ x w) ∨
    (i ≠ v ∧ i ≠ w ∧ x i)
  apply Rectangle.of_factor u y
  intro i hi j hj
  have jv := (hr.only hj).1
  have jw : j ≠ w := fun he => (hr.only hj).2 (he.symm ▸ hw)
  have aT : a = j → a ∈ T := fun he => he.symm ▸ hj
  have bT : b = j → b ∈ T := fun he => he.symm ▸ hj
  have hvw := p.ne h.L.right
  have kv : E v j ↔ j = a := ⟨fun e => (h.L.only j e).resolve_right jw,fun he => he.symm ▸ h.L.left⟩
  have kw : E w j ↔ j = b := ⟨fun e => (h.R.only j e).resolve_left jv,fun he => he.symm ▸ h.R.right⟩
  have ka : a ∈ T → b ∈ T → False := by
    intro sa sb
    exact bad.elim (hr.only sa).2 (hr.only sb).2
  have sw := h.smooth p
  have q : (j = a ∨ j = b) ↔ x w ∧ y j := (sw j jv).symm.trans (r w hw j hj)
  by_cases iv : i = v
  · subst i
    simp only [u,kv,hvw]
    grind
  by_cases iw : i = w
  · subst i
    simp only [u,kw,hvw.symm]
    grind
  simp [u,iv,iw]
  rw [← r i ((mem_insert_iff.mp hi).resolve_left iv) j hj]
  by_cases ia : i = a
  · subst i
    have hn := (s.only ((mem_insert_iff.mp hi).resolve_left iv)).2
    have hjv : ¬E v j := by rw [kv]; exact fun eq => hn (aT eq.symm)
    simp [flip,hjv]
  simp [h.L.excl ia iw,flip]


theorem ShortPath.obstruction (h : ShortPath E a v w b) (p : Prime E)
    (s : Split (flip E v) v S T) (hw : w ∈ S) :
    ∃ t, t ≠ v ∧ t ≠ w ∧ Two E t a b := by
  have := p.finite
  have hr := s.rev (p.flip v)
  obtain ⟨ha,hb⟩ := h.insert p s hw
  let D := S \ {w}
  have exc (i : V) (hi : i ∈ D) : ¬ E v i ∧ ¬ E w i := by
    have hn := s.only hi.1
    exact ⟨h.L.excl (fun e => hn.2 (e.symm ▸ ha)) hi.2,
      h.R.excl hn.1 (fun e => hn.2 (e.symm ▸ hb))⟩
  have no (i : V) (hi : i ∈ D) (j : V) (hj : j ∈ Dᶜ) (e : E i j) : j ∈ T := by
    have hjv : j ≠ v := fun eq => (exc i hi).1 (eq ▸ p.symm e)
    have hjw : j ≠ w := fun eq => (exc i hi).2 (eq ▸ p.symm e)
    exact (s.exhaust _ hjv).resolve_left fun hs => hj ⟨hs,hjw⟩
  have rect : Rectangle E D Dᶜ := by
    intro i hi j hj e k hk l hl
    by_cases hl' : l ∈ T
    · have q := s.rect i hi.1 j (no i hi j hj e) ((flip_far (exc i hi).1 j).mpr e)
        k hk.1 l hl'
      rwa [flip_far (exc i hi).1,flip_far (exc k hk).1,flip_far (exc k hk).1] at q
    · exact iff_of_false (fun f => hl' (no k hk l hl f))
        (fun f => hl' (no i hi l hl f.2))
  have hs : D.Subsingleton := by
    rcases p.simple D rect with e|e
    · exact e
    have st : T ⊆ Dᶜ := fun _ hi hj => (hr.only hi).2 hj.1
    have := ncard_le_one_iff_subsingleton.mpr (show T.Subsingleton from fun _ hi _ hj => e (st hi) (st hj))
    have := s.right
    omega
  have hp : 0 < D.ncard := by
    have := ncard_sdiff_add_ncard_of_subset (show ({w} : Set V) ⊆ S from singleton_subset_iff.mpr hw)
    rw [ncard_singleton] at this
    have := s.left
    unfold D
    omega
  obtain ⟨t,ht⟩ := (ncard_pos).mp hp
  have ht' := (s.only ht.1).2
  refine ⟨t,(s.only ht.1).1,ht.2,Two.of_prime p
    (fun e => ht' (e.symm ▸ ha)) (fun e => ht' (e.symm ▸ hb)) ?_⟩
  intro i e
  have htj := no t ht i (fun hi => p.ne e (hs ht hi)) e
  have ewa : flip E v w a := (h.smooth p a (hr.only ha).1).mpr (Or.inl rfl)
  have he := (s.rect w hw a ha ewa t ht.1 i htj).mp ((flip_far (exc t ht).1 i).mpr e)
  exact (h.smooth p i (hr.only htj).1).mp he.2

theorem ShortPath.fails (h : ShortPath E a v w b) (p : Prime E) (hn : 6 ≤ Nat.card V)
    (s : ¬Prime (drop (flip E v) v)) :
    ∃ t, t ≠ v ∧ t ≠ w ∧ Two E t a b := by
  obtain ⟨S,T,q⟩ := Split.lift (p.flip v) hn v s
  rcases q.exhaust w (p.ne h.R.left) with i|i
  · exact h.obstruction p q i
  · exact h.obstruction p (q.rev (p.flip v)) i


theorem ShortPath.bridge (h : ShortPath E a v w b) (p : Prime E) (hn : 6 ≤ Nat.card V)
    (tv : t ≠ v) (tw : t ≠ w) (ht : Two E t a b) {q : V}
    (e : Two E a t q ∨ Same E t a q) : False := by
  have := p.finite
  have av := p.symm h.L.left
  have va := p.ne h.L.left
  have vw := p.ne h.L.right
  have aw := h.L.diff
  have at' := p.ne (p.symm ht.left)
  have bound (i : V) (hi : E a i) : i = v ∨ i = t ∨ i = w ∨ i = b := by
    rcases e with e|e
    · have eq := (e.only v av).resolve_left tv.symm
      rcases e.only i hi with e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inl (e.trans eq.symm)
    · have qpair : q = v ∨ q = w := by
        by_cases hq : v = q
        · exact .inl hq.symm
        have hqv := (e.twin v va hq tv.symm).mp av
        exact .inr ((h.L.only _ (p.symm hqv)).resolve_left e.diff.symm)
      by_cases eq : i = q
      · subst i; tauto
      by_cases et : i = t
      · exact .inr (.inl et)
      have he := (e.twin i (p.ne hi).symm eq et).mp hi
      rcases qpair with rfl|rfl
      · exact .inr (.inr (.inl ((h.L.only _ he).resolve_left (p.ne hi).symm)))
      · have := h.R.only _ he
        tauto
  let D : Set V := {a,v,w,t}
  have card : D.ncard = 4 :=
    ncard_eq_four.mpr ⟨a,v,w,t,va.symm,aw,at',vw,tv.symm,tw.symm,rfl⟩
  apply p.no_split (S := D) (by omega) (by omega)
  have out (i : V) (hi : i ∈ D) (j : V) (hj : j ∈ Dᶜ) (ee : E i j) : j = b := by
    simp [D] at hi hj
    rcases hi with rfl|rfl|rfl|rfl
    · have := bound _ ee; tauto
    · have := h.L.only _ ee; tauto
    · have := h.R.only _ ee; tauto
    · have := ht.only _ ee; tauto
  apply Rectangle.of_factor (fun i => E i b) (· = b)
  intro i hi j hj
  exact ⟨fun e => ⟨out i hi j hj e ▸ e,out i hi j hj e⟩,fun e => e.2.symm ▸ e.1⟩

theorem ShortPath.forbid (h : ShortPath E a v w b) (p : Prime E) (hn : 6 ≤ Nat.card V)
    (tv : t ≠ v) (tw : t ≠ w) (ht : Two E t a b) {x y : V} (s : PairCut E t x y) :
    False := by
  have aux (x y : V) (g : Two E x t y ∨ Same E t x y) : False := by
    have et : E t x := g.elim (fun e => p.symm e.left) (fun e => e.touch)
    rcases ht.only _ et with rfl|rfl
    · exact h.bridge p hn tv tw ht g
    · exact h.rev.bridge p hn tw tv ht.rev g
  rcases s.classify p with e|e|e|e
  · exact aux _ _ (.inl e)
  · exact aux _ _ (.inl e)
  · exact aux _ _ (.inr e)
  · exact aux _ _ (.inr e)

end Rank2.Internal.Naji
