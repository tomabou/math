import NR53.HotStage
import NR53.Continue

/-! If the marked members of a block come from two finer blocks, one unit is available at its center. The marks can be much sparser than the ambient ground set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Activity
open Finset Classical Skew.Hubs Stages
variable {I : Type} [Fintype I] [DecidableEq I] {M : Finset I}
  {a b c : Stage I} {i j : I} {f g : I → I}

def splitAt (M : Finset I) (f g : I → I) (i : I) :=
  g i = i ∧ ∃ j ∈ M, g j = g i ∧ f j ≠ f i

theorem split_count (M : Finset I) (p : ∀ i, g (f i) = g i) :
    #(M.filter (splitAt M f g)) + #(M.image g) ≤ #(M.image f) := by
  let A := M.filter (splitAt M f g)
  have key {i j} (u : i ∈ A) (v : j ∈ A) (q : f i = f j) : i = j := by
    rw [← (mem_filter.mp u).2.1,← (mem_filter.mp v).2.1,← p i,← p j,q]
  have sub : A.image f ⊆ M.image f := image_mono f (filter_subset _ _)
  have l : M.image g ⊆ (M.image f \ A.image f).image g := by
    intro k e
    obtain ⟨i,u,rfl⟩ := mem_image.mp e
    by_cases r : f i ∈ A.image f
    · obtain ⟨t,a,b⟩ := mem_image.mp r
      obtain ⟨g₀,j,v,z,w⟩ := (mem_filter.mp a).2
      refine mem_image.mpr ⟨f j,mem_sdiff.mpr ⟨mem_image_of_mem _ v,?_⟩,
        by rw [p,z,← p t,b,p]⟩
      intro h
      obtain ⟨r,d,l⟩ := mem_image.mp h
      have y : r = t := by rw [← (mem_filter.mp d).2.1,← p r,l,p,z,g₀]
      subst r
      exact w l.symm
    · exact mem_image.mpr ⟨f i,mem_sdiff.mpr ⟨mem_image_of_mem _ u,r⟩,p i⟩
  have y : #(A.image f) = #A := card_image_iff.mpr (fun i u j v => key u v)
  have e := (card_le_card l).trans card_image_le
  rw [card_sdiff_of_subset sub,y] at e
  have q := card_le_card sub
  rw [y] at q
  change #A + _ ≤ _
  omega

/-! Each orientation induces two partitions. Expanding parts only merge. All remaining parts only split if expanded axes are made singleton blocks in that partition. -/
def hot (a : Stage I) := a.hotOnly.pin
def cold (a : Stage I) (i : I) := if a.level i = 2 then i else a.pin i

def lost (a c : Stage I) (i : I) := Falling a i ∧ ¬Falling c i

def weight (a : Stage I) (i : I) :=
  if a.level i = 2 then 3 - min 3 (a.groupAt i).card
  else 4 + min 3 (a.groupAt i).card

structure Step (a c : Stage I) : Prop where
  grows : ∀ i, a.level i = 2 → c.level i = 2
  join : ∀ i, hot c (hot a i) = hot c i
  refine_ : ∀ i, cold a (cold c i) = cold a i

def Higher (a : Stage I) (p : I → ℤ) (i : I) :=
  a.level i ≠ 2 ∧ (a.groupAt i).card ≤ 2 ∧ ∃ j ∈ a.groupAt i, p j < p (a.pin i)

def credit (a : Stage I) (p : I → ℤ) (i : I) :=
  2 * weight a i + (if Higher a p i then 1 else 0)

def Receipts (M : Finset I) (a c : Stage I) (p q : I → ℤ) :=
  ∀ i ∈ M, lost a c i → credit c q i = credit a p i →
    splitAt M (hot a) (hot c) i ∨ splitAt M (cold c) (cold a) i

theorem hot_at (e : a.level i = 2) : hot a i = a.pin i := ite_eq_left e
theorem cold_at (e : a.level i ≠ 2) : cold a i = a.pin i := ite_eq_right e

theorem hot_part (l : a.level i = 2) : hot a j = hot a i ↔ j ∈ a.groupAt i := by
  rw [hot_at l,Stage.groupAt,a.member]
  by_cases h : a.level j = 2
  · rw [hot_at h]
  have t : a.pin j ≠ a.pin i := fun z => h ((a.common j).symm.trans
    ((congrArg a.level z).trans ((a.common i).trans l)))
  have q : j ≠ a.pin i := fun z => h ((congrArg a.level z).trans ((a.common i).trans l))
  simp [hot,Stage.hotOnly,h,t,q]

theorem cold_part (l : a.level i ≠ 2) : cold a j = cold a i ↔ j ∈ a.groupAt i := by
  rw [cold_at l,Stage.groupAt,a.member]
  by_cases h : a.level j = 2
  · have t : a.pin j ≠ a.pin i := fun z => l ((a.common i).symm.trans
      ((congrArg a.level z.symm).trans ((a.common j).trans h)))
    have q : j ≠ a.pin i := fun z => l ((a.common i).symm.trans
      ((congrArg a.level z.symm).trans h))
    simp [cold,h,t,q]
  · rw [cold_at h]

theorem Step.larger (v : Step a c) (l : a.level i = 2) : a.groupAt i ⊆ c.groupAt i := by
  intro j t
  rw [← hot_part (v.grows i l),← v.join j,← v.join i,(hot_part l).mpr t]

theorem Step.smaller (v : Step a c) (l : c.level i ≠ 2) : c.groupAt i ⊆ a.groupAt i := by
  intro j t
  rw [← cold_part (mt (v.grows i) l),← v.refine_ j,← v.refine_ i,(cold_part l).mpr t]

theorem Step.weight_le (v : Step a c) (i) : weight c i ≤ weight a i := by
  unfold weight
  by_cases h : a.level i = 2
  · have := card_le_card (v.larger h)
    rw [ite_eq_left h,ite_eq_left (v.grows i h)]
    omega
  rw [ite_eq_right h]
  split
  · omega
  next l => have := card_le_card (v.smaller l);omega

theorem credit_le (a : Stage I) (p : I → ℤ) (i : I) : credit a p i ≤ 15 := by
  unfold credit weight;split_ifs <;> omega

theorem credit_eq {p q : I → ℤ} (e : credit c q i = credit a p i) :
    weight c i = weight a i ∧ (Higher a p i ↔ Higher c q i) := by
  unfold credit at e
  split_ifs at e <;> first | omega | exact ⟨by omega,by tauto⟩

/-! The only local price comparison needed is on a shrinking part with at most two members. A switch of its pivot at an equal-price endpoint consumes the strict comparison. -/
section
variable {p q : I → ℤ}

structure Travel (a c : Stage I) (p q : I → ℤ) : Prop where
  higher : ∀ i, a.level i ≠ 2 → ∀ j ∈ a.groupAt i,
    q j < q (a.pin i) → p j < p (a.pin i)
  swap : ∀ i, c.level i ≠ 2 → a.groupAt i = c.groupAt i → a.pin i ≠ c.pin i →
    p (c.pin i) < p (a.pin i) ∧ q (a.pin i) = q (c.pin i)
  live : ∀ i, c.level i ≠ 2 → a.groupAt i = c.groupAt i →
    a.level i = 1 → c.level i = 1

theorem Step.small_equal (v : Step a c) (l : c.level i ≠ 2)
    (s : (c.groupAt i).card ≤ 2) (e : weight c i = weight a i) :
    a.groupAt i = c.groupAt i := by
  rw [weight,weight,ite_eq_right l,ite_eq_right (mt (v.grows i) l)] at e
  exact (eq_of_subset_of_card_le (v.smaller l) (by omega)).symm

theorem Travel.tied (d : Travel a c p q) (l : c.level i ≠ 2)
    (s : (c.groupAt i).card ≤ 2) (e : a.groupAt i = c.groupAt i) (r : a.pin i ≠ c.pin i) :
    ¬Higher c q i := by
  rintro ⟨_,_,j,t,b⟩
  have u := (d.swap i l e r).2
  have h : a.pin i ∈ c.groupAt i := e ▸ a.center i
  have g : ({a.pin i,c.pin i} : Finset I) = c.groupAt i := by
    apply eq_of_subset_of_card_le (insert_subset h (singleton_subset_iff.mpr (c.center i)))
    simpa [r] using s
  rw [← g] at t
  rcases mem_insert.mp t with y|y
  · rw [y,u] at b;exact lt_irrefl _ b
  · rw [mem_singleton.mp y] at b;exact lt_irrefl _ b

theorem Step.no_gain (v : Step a c) (d : Travel a c p q) (i) :
    credit c q i ≤ credit a p i := by
  have z := v.weight_le i
  have r (h : Higher c q i) (g : weight c i = weight a i) : Higher a p i := by
    obtain ⟨l,s,j,m,y⟩ := h
    have e := v.small_equal l s g
    have u := mt (v.grows i) l
    have b : a.pin i = c.pin i := by
      by_contra k
      exact d.tied l s e k ⟨l,s,j,m,y⟩
    rw [← e] at m s
    rw [← b] at y
    exact ⟨u,s,j,m,d.higher i u j m y⟩
  unfold credit
  split_ifs <;> try omega
  by_contra h
  have y := r (by assumption) (by omega)
  contradiction

end

end NR53.Activity
