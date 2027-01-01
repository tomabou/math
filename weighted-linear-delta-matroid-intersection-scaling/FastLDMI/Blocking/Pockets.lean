import FastLDMI.Blocking.Regions

/-!
Pockets form a partition. Two distinct surviving positions interact
at the enclosing cut time, independently of which coordinates in
their pockets participate in the bilinear form.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}


theorem Frontier.rep (q : Frontier M F d P) (m : C ∈ P)
    (a : Awake P x) (b : Awake P y) (u : x ∈ C) (w : y ∈ C) : x = y := by
  obtain ⟨j,_,r⟩ := (q.done _ m).branch q.valid.dual.proper
  have t := split_eq (q.proper m) r
  exact ((t _ u).mp (a _ m)).trans ((t _ w).mp (b _ m)).symm

theorem Frontier.cover (q : Frontier M F d P) (m : C ∈ P) (u : i ∈ C)
    (w : i ∈ pocket P x) : C ⊆ pocket P x := by
  have full (h : x ∈ C) : C ⊆ pocket P x :=
    fun _ a => pocket_mem.mpr (.inr ⟨_,m,h,a⟩)
  rcases pocket_mem.mp w with rfl | ⟨D,n,h,r⟩
  · exact full u
  rcases q.lam m n with f|f|f
  · exact fun _ a => pocket_mem.mpr (.inr ⟨_,n,h,f a⟩)
  · exact full (f h)
  exact False.elim (disjoint_left.mp f u r)

theorem Frontier.owner (q : Frontier M F d P) (a : Awake P x) (b : Awake P y)
    (u : x ∈ pocket P y) : x = y := by
  rcases pocket_mem.mp u with rfl | ⟨C,m,w,h⟩
  · rfl
  exact q.rep m a b h w

theorem Frontier.unique (q : Frontier M F d P) (a : Awake P x) (b : Awake P y)
    (u : i ∈ pocket P x) (w : i ∈ pocket P y) : x = y := by
  apply q.owner a b
  rcases pocket_mem.mp u with rfl|⟨C,m,h,r⟩
  · exact w
  exact q.cover m r w h

theorem Frontier.maximal (q : Frontier M F d P) (h : ¬ClearAt P x) : pocket P x ∈ P := by
  unfold ClearAt at h
  push Not at h
  obtain ⟨C,m,b⟩ := h
  let D := P.filter (x ∈ ·)
  obtain ⟨E,e,u⟩ := exists_max_image D card ⟨C,mem_filter.mpr ⟨m,b⟩⟩
  obtain ⟨p,r⟩ := mem_filter.mp e
  have eq : pocket P x = E := by
    ext i
    refine ⟨fun a => ?_, fun t => pocket_mem.mpr (.inr ⟨_,p,r,t⟩)⟩
    rcases pocket_mem.mp a with rfl|⟨H,n,k,w⟩
    · exact r
    rcases q.lam n p with g|g|g
    · exact g w
    · rw [eq_of_subset_of_card_le g (u _ (mem_filter.mpr ⟨n,k⟩))]
      exact w
    exact False.elim (disjoint_left.mp g k r)
  exact eq.symm ▸ p

theorem Frontier.locate (q : Frontier M F d P) (i : V T I R) :
    ∃ x, Awake P x ∧ i ∈ pocket P x := by
  by_cases h : ClearAt P i
  · exact ⟨i,fun C m g => h C m (Node.includes_guard (.inl (q.done _ m)) q.valid _ g),
      pocket_self _ _⟩
  have p := q.maximal h
  obtain ⟨a,_,hi,b⟩ := (q.done _ p).branch q.valid.dual.proper
  refine ⟨tip a,?_,pocket_mem.mpr (.inr ⟨_,p,hi,pocket_self _ _⟩)⟩
  intro C m k
  exact b (q.cover m (proper_bud (q.proper m) a k) hi k)

theorem Frontier.exposed (q : Frontier M F d P) (w : Awake P (tip a))
    (r : ¬ClearAt P (tip a)) :
    ExistsCut F (pocket P (tip a)) ∧ splits (pocket P (tip a)) a :=
  ⟨q.done _ (q.maximal r),pocket_self _ _,w _ (q.maximal r)⟩

theorem Focus.lower (f : Focus M F d P H) (r : x ∈ H)
    (w : ¬ClearAt P x) : pocket P x ⊂ H :=
  (f.toFrontier.next f.node f.fresh (f.maximal w)).resolve_right
    (fun u => disjoint_left.mp u (pocket_self _ _) r)

theorem Focus.child (f : Focus M F d P H) (m : bud a ∈ H) (u : a ∈ F.used) :
    ¬ClearAt P (tip a) := by
  obtain ⟨e,b,t,h⟩ := f.valid.retained _ u
  have c : ExistsCut F e.1 := ⟨_,b,rfl⟩
  have ht := f.node.bud_tip f.valid _ m
  rcases Node.lam (.inl c) f.valid f.node with r|r|r
  · exact fun k => k _ (f.ready _ c ⟨r,fun g => h (g m)⟩) t
  · exact False.elim (h (r m))
  exact False.elim (disjoint_left.mp r t ht)

theorem cut_order (v : F.Valid M d) (h : ExistsCut F C) (e : C ⊂ H) :
    F.atCut d C < F.atCut d H := by
  unfold atCut
  apply sub_lt_sub_left
  refine List.sum_lt_sum _ _ ?_ ?_
  · intro w _
    by_cases b : H ⊆ w.1
    · rw [if_pos b,if_pos (e.1.trans b)]
    rw [if_neg b]
    split <;> simp
  obtain ⟨w,a,rfl⟩ := h
  refine ⟨w,a,?_⟩
  rw [if_neg e.2,if_pos (Subset.rfl)]
  exact_mod_cast v.positive _ a

theorem root_time (v : F.Valid M d) : F.atCut d univ = d := by
  unfold atCut
  have e (w) (m : w ∈ F.cuts) : ¬(univ : Finset (V T I R)) ⊆ w.1 :=
    fun h => ExistsCut.ne (F := F) (C := w.1) ⟨_,m,rfl⟩ v
      (Subset.antisymm (subset_univ _) h)
  have z := List.map_congr_left (l := F.cuts)
    (f := fun w => if univ ⊆ w.1 then (w.2:ℤ) else 0) (g := fun _ => (0:ℤ))
    (by intro w m; simp [e _ m])
  rw [z]
  simp

theorem Node.time_bounds (n : Node F H) (v : F.Valid M d) :
    0 ≤ F.atCut d H ∧ F.atCut d H ≤ d := by
  rcases n with w|rfl
  · have le := cut_order v w (ssubset_univ_iff.mpr (w.ne v))
    rw [root_time v] at le
    obtain ⟨a,_,s⟩ := w.branch v.dual.proper
    obtain ⟨e,m,rfl⟩ := w
    obtain ⟨k,g⟩ := v.on_shell m s
    exact ⟨k.trans g.le,le.le⟩
  simp [root_time v]

theorem Focus.time (f : Focus M F d P H) (m : x ∈ H) (u : ClearAt P x) :
    F.time d x = F.atCut d H := by
  unfold HI.Frozen.time mass atCut
  congr 2
  apply List.map_congr_left
  intro e he
  have eq : x ∈ e.1 ↔ H ⊆ e.1 := by
    refine ⟨fun t => ?_,fun b => b m⟩
    have a : ExistsCut F e.1 := ⟨_,he,rfl⟩
    rcases f.node.lam f.valid (.inl a) with b|b|b
    · exact b
    · by_contra h
      exact u _ (f.ready _ a ⟨b,h⟩) t
    exact False.elim (disjoint_left.mp b m t)
  simp only [eq]

theorem Focus.joint (f : Focus M F d P H) (m : x ∈ H) (n : y ∈ H)
    (u : Awake P x) (w : Awake P y) (ne : x ≠ y)
    (a : i ∈ pocket P x) (b : j ∈ pocket P y) :
    F.joint d i j = F.atCut d H := by
  unfold HI.Frozen.joint overlap atCut
  congr 2
  apply List.map_congr_left
  intro e he
  have eq : i ∈ e.1 ∧ j ∈ e.1 ↔ H ⊆ e.1 := by
    refine ⟨?_,fun r => ⟨r (f.inside m a),r (f.inside n b)⟩⟩
    rintro ⟨p,r⟩
    have h : ExistsCut F e.1 := ⟨_,he,rfl⟩
    rcases f.node.lam f.valid (.inl h) with c|c|c
    · exact c
    · by_contra e'
      have z := f.ready _ h ⟨c,e'⟩
      exact ne (f.unique u w a (f.cover z r b p))
    exact False.elim (disjoint_left.mp c (f.inside m a) p)
  simp only [eq]

theorem Focus.pair (f : Focus M F d P H) (m : fst b ∈ H) (u : Awake P (fst b)) :
    F.level d (fst b) + F.level d (snd b) = 2 * F.atCut d H + 2 := by
  rw [f.valid.pair_level,f.time m u]
  ring

theorem Focus.aux (f : Focus M F d P H) (m : bud a ∈ H) (u : Awake P (tip a))
    (w : a ∈ F.used) :
    F.level d (bud a) + F.level d (tip a) = 2 * F.atCut d H := by
  rw [f.valid.aux_level w,f.valid.aux_joint,f.time m u]

end
end FastLDMI.Blocking.Regions
