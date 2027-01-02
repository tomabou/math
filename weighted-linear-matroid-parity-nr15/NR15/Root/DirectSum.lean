import NR15.Root.Pieces

/-! Gluing a tight augmentation to a tight selection in disjoint
positive-cut classes. We do not assume that an arbitrary partition
of the symmetric difference works in both directions. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff
variable {F L : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {w : Fin p → ℤ} {B J K X J' : Selection p} {I T U V : Selection r}

theorem hit_next [DecidableEq L] (P : Partition A J X T U L) (k : L) (a : Fin p) :
    a ∈ B ∆ P.next k ↔
    (a ∈ B ∆ J ∧ P.pair a ≠ k) ∨ (a ∈ B ∆ X ∧ P.pair a = k) := by
  by_cases z : P.pair a = k <;> simp [Partition.next,Finset.mem_symmDiff,z]

/-- Remove just one outside augmentation. For that fixed unit set keep
a support-maximal subset of the original support. -/
theorem restore (h : Feasible A w D B I) (x : Tight A w D B I J T)
    (ne : T ≠ I) :
    ∃ J' V, Tight A w D B I J' V ∧ T ⊆ V ∧ (V \ T).card = 2 ∧
      B ∆ J' ⊆ B ∆ J ∧
      ∀ N, Tight A w D B I N V → B ∆ J' ⊆ B ∆ N → B ∆ N ⊆ B ∆ J → B ∆ N ⊆ B ∆ J' := by
  classical
  obtain ⟨i,hi,ni⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨x.sub,ne⟩)
  obtain ⟨P⟩ := partition_exists x.basis h.basis
  let k := P.unit i
  have y : Tight A w D B I B I := Tight.refl h.basis
  have iso (j) (hj : j ∈ T \ I) : ¬D.same j i :=
    ((mem_sdiff.mp hj).2 (x.sub (mem_sdiff.mp hj).1)).elim
  obtain ⟨sub,two⟩ := gain_block h x y P (mem_sdiff.mpr ⟨hi,ni⟩) iso
  let V := P.rest k
  let C := univ.filter (fun N : Selection p => Tight A w D B I N V ∧ B ∆ N ⊆ B ∆ J)
  have ex : C.Nonempty := by
    refine ⟨P.next k,mem_filter.mpr ⟨mem_univ _,tie_blocks h x y P k,?_⟩⟩
    intro a ha
    rcases (hit_next P _ a).mp ha with g|g
    · exact g.1
    · simp at g
  obtain ⟨J',hj,m⟩ := exists_max_image C (fun N => (B ∆ N).card) ex
  obtain ⟨t,s⟩ := (mem_filter.mp hj).2
  refine ⟨J',V,t,sub,two,s,?_⟩
  intro N u lo up
  exact (eq_of_subset_of_card_le lo (m N (mem_filter.mpr ⟨mem_univ _,u,up⟩))).ge

theorem overlap_eq (sep : Apart D I T U) (v : V ⊆ I) (s : T ⊆ V) :
    (V ∩ U) \ T = V \ T ∧ T \ (V ∩ U) = I \ U ∧
    T ∪ (V ∩ U) = V ∧ T ∩ (V ∩ U) = T ∩ U := by
  have cr : V \ T ⊆ U :=
    fun _ g => sep.symm.cover (mem_sdiff.mpr ⟨v (mem_sdiff.mp g).1,(mem_sdiff.mp g).2⟩)
  have sub := sep.cover
  refine ⟨?_,?_,?_,?_⟩ <;> ext j
  all_goals
    have a : j ∈ V \ T → j ∈ U := fun q => cr q
    have b : j ∈ I \ U → j ∈ T := fun q => sub q
    have c : j ∈ T → j ∈ V := fun q => s q
    have d : j ∈ V → j ∈ I := fun q => v q
    simp only [mem_sdiff,mem_inter,mem_union] at a b ⊢
    tauto

/-- A single augmentation from a different site can be appended:
all previously chosen changes are kept, and no change outside the
two supports is made. -/
def Attached (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e) (B : Selection p)
    (I : Selection r) (J : Selection p) (T : Selection r) (K : Selection p)
    (U : Selection r) : Prop :=
  ∃ X, Tight A w D B I X (T ∩ U) ∧ B ∆ J ⊆ B ∆ X ∧ B ∆ X ⊆ (B ∆ J) ∪ (B ∆ K)

theorem extend_step (h : Feasible A w D B I) (no : NoNeutral A w D B I)
    (x : Tight A w D B I J T) (y : Tight A w D B I K U)
    (sep : Apart D I T U) (two : (I \ U).card = 2)
    (x' : Tight A w D B I J' V) (s : T ⊆ V) (gap : (V \ T).card = 2)
    (sub : B ∆ J' ⊆ B ∆ J)
    (m : ∀ N, Tight A w D B I N V → B ∆ J' ⊆ B ∆ N → B ∆ N ⊆ B ∆ J → B ∆ N ⊆ B ∆ J')
    (prev : Attached A w D B I J' V K U) :
    Attached A w D B I J T K U := by
  obtain ⟨X,t,lo,up⟩ := prev
  obtain ⟨P⟩ := partition_exists x.basis t.basis
  obtain ⟨a,b,c,d⟩ := overlap_eq sep x'.sub s
  have nb : ((V ∩ U) \ T).card = 2 := by rw [a,gap]
  have na : (T \ (V ∩ U)).card = 2 := by rw [b,two]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((V ∩ U) \ T).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (T \ (V ∩ U)).card by omega)
  have apart (z) (hz : z ∈ T \ (V ∩ U)) (l) (hl : l ∈ (V ∩ U) \ T) :
      ¬D.same z l := by
    rw [a] at hl
    rw [b] at hz
    exact sep.symm z hz l (mem_sdiff.mpr ⟨x'.sub (mem_sdiff.mp hl).1,(mem_sdiff.mp hl).2⟩)
  have g := gain_whole h x t P hi (fun z q => apart z q i hi) nb
  have l := drop_whole h x t P hj (apart j hj) na
  rw [c] at g
  rw [d] at l
  have ne : P.unit j ≠ P.unit i :=
    fun eq => apart j hj i hi (block_same h x t P (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).1 eq)
  have u := tie_blocks h x t P (P.unit i)
  rw [g] at u
  have dis := disjoint_left.mp (disjoint_one h no u y (sep.mono s) two)
  have restored : B ∆ P.next (P.unit i) ⊆ B ∆ J' := by
    apply m _ u
    · intro z hz
      rw [hit_next]
      by_cases q : P.pair z = P.unit i
      · exact .inr ⟨lo hz,q⟩
      · exact .inl ⟨sub hz,q⟩
    · intro z hz
      rcases (hit_next P _ z).mp hz with g|g
      · exact g.1
      rcases mem_union.mp (up g.1) with a|a
      · exact sub a
      exact (dis hz a).elim
  have y' := tie_blocks h x t P (P.unit j)
  rw [l] at y'
  refine ⟨_,y',?_,?_⟩
  · intro z hz
    rw [hit_next]
    by_cases q : P.pair z = P.unit j
    · exact .inr ⟨lo (restored ((hit_next P _ z).mpr (.inl ⟨hz,q.trans_ne ne⟩))),q⟩
    · exact .inl ⟨hz,q⟩
  · intro z hz
    rcases (hit_next P _ z).mp hz with g|g
    · exact mem_union_left _ g.1
    exact union_subset_union sub (Subset.refl _) (up g.1)

theorem attach_one {J : Selection p} {T : Selection r} (h : Feasible A w D B I) (no : NoNeutral A w D B I)
    (x : Tight A w D B I J T) (y : Tight A w D B I K U)
    (sep : Apart D I T U) (two : (I \ U).card = 2) :
    Attached A w D B I J T K U := by
  by_cases z : T = I
  · subst T
    rw [no _ x]
    refine ⟨K,?_,by simp,by simp⟩
    rwa [inter_eq_right.mpr y.sub]
  obtain ⟨J',V,t,s,a,q,m⟩ := restore h x z
  have prev := attach_one h no t y (sep.mono s) two
  exact extend_step h no x y sep two t s a q m prev
termination_by (I \ T).card
decreasing_by
  have := card_sdiff_add_card_eq_card s
  have := card_sdiff_add_card_eq_card t.sub
  have := card_sdiff_add_card_eq_card x.sub
  omega

end NR15.Root
