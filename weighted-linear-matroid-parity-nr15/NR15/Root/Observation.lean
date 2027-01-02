import NR53.Observe

/-! Exact tracking of root ties under observations. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset
open scoped symmDiff
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {D : Prices r e} {w c : Fin p → ℤ}
  {B J K : Selection p} {I S T : Selection r}

def Agrees (H J K : Selection p) : Prop := ∀ i ∈ H, (i ∈ J ↔ i ∈ K)

theorem agrees_diff : Agrees (B ∆ J) J K ↔ B ∆ J ⊆ B ∆ K := by
  constructor
  · intro h i hi
    have q := h i hi
    simp only [Finset.mem_symmDiff] at hi ⊢
    tauto
  · intro h i hi
    have q := h hi
    simp only [Finset.mem_symmDiff] at hi q
    tauto

theorem agrees_univ : Agrees univ J K ↔ K = J := by
  constructor
  · intro h
    exact Finset.ext fun i => (h i (mem_univ i)).symm
  · rintro rfl i _
    rfl

def observe (w : Fin p → ℤ) (J H : Selection p) (i : Fin p) : ℤ :=
  if i ∈ H then (if i ∈ J then w i - 4 else w i + 4) else w i

theorem observe_cost (w : Fin p → ℤ) (J H K : Selection p) :
    cost (observe w J H) K =
      cost w K + 4*(K ∩ (H \ J)).card - 4*(K ∩ (H ∩ J)).card := by
  have eq (i : Fin p) :
      observe w J H i = w i + 4*(if i ∈ H \ J then 1 else 0) -
        4*(if i ∈ H ∩ J then 1 else 0) := by
    by_cases a : i ∈ H <;> by_cases b : i ∈ J <;> simp [observe,a,b]
  simp only [cost,eq,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_boole,
    filter_mem_eq_inter]

theorem observe_origin (w : Fin p → ℤ) (J H : Selection p) :
    cost (observe w J H) J = cost w J - 4*(H ∩ J).card := by
  have z : J ∩ (H \ J) = ∅ := by
    ext i
    simp only [mem_inter,mem_sdiff,notMem_empty]
    tauto
  have l : J ∩ (H ∩ J) = H ∩ J := inter_eq_right.mpr inter_subset_right
  rw [observe_cost,z,l,card_empty]
  omega

variable {H : Selection p}
theorem observe_slack (w : Fin p → ℤ) (D : Prices r e) (J H K : Selection p)
    (S T : Selection r) :
    slack (observe w J H) D J S K T =
      slack w D J S K T + 4*(K ∩ (H \ J)).card + 4*((H ∩ J) \ K).card := by
  have q := card_sdiff_add_card_inter (H ∩ J) K
  rw [inter_comm (H ∩ J) K] at q
  unfold slack potential
  rw [observe_origin,observe_cost]
  omega

theorem observe_mono (w : Fin p → ℤ) (D : Prices r e) (J H K : Selection p)
    (S T : Selection r) :
    slack w D J S K T ≤ slack (observe w J H) D J S K T := by
  rw [observe_slack]
  omega

theorem observe_equal :
    slack (observe w J H) D J S K T = slack w D J S K T ↔ Agrees H J K := by
  rw [observe_slack]
  constructor
  · intro h
    have a : K ∩ (H \ J) = ∅ := card_eq_zero.mp (by omega)
    have b : (H ∩ J) \ K = ∅ := card_eq_zero.mp (by omega)
    intro i hi
    constructor
    · exact fun q => sdiff_eq_empty_iff_subset.mp b (mem_inter.mpr ⟨hi,q⟩)
    · intro q
      by_contra n
      have m : i ∈ K ∩ (H \ J) := mem_inter.mpr ⟨q,mem_sdiff.mpr ⟨hi,n⟩⟩
      rw [a] at m
      exact notMem_empty _ m
  · intro h
    have a : K ∩ (H \ J) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i q
      obtain ⟨u,v⟩ := mem_inter.mp q
      obtain ⟨x,y⟩ := mem_sdiff.mp v
      exact y ((h i x).mpr u)
    have b : (H ∩ J) \ K = ∅ := by
      apply sdiff_eq_empty_iff_subset.mpr
      intro i q
      obtain ⟨u,v⟩ := mem_inter.mp q
      exact (h i u).mp v
    simp [a,b]

theorem observe_feasible (x : Feasible A w D J S) (H : Selection p) :
    Feasible A (observe w J H) D J S :=
  ⟨x.basis,x.odd,fun _ _ sub y => (x.lower _ _ sub y).trans (observe_mono _ _ _ _ _ _ _)⟩

theorem observe_tight (x : Feasible A w D J S) :
    Tight A (observe w J H) D J S K T ↔ Tight A w D J S K T ∧ Agrees H J K := by
  constructor
  · intro t
    have lo := (D.nonneg S T).trans (x.lower K T t.sub t.basis)
    have up := (observe_mono w D J H K S T).trans t.exactCost.le
    have eq := le_antisymm up lo
    exact ⟨⟨t.basis,t.sub,eq⟩,observe_equal.mp (t.exactCost.trans eq.symm)⟩
  · rintro ⟨t,h⟩
    exact ⟨t.basis,t.sub,(observe_equal.mpr h).trans t.exactCost⟩

def NoNeutral (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) : Prop :=
  ∀ K, Tight A w D B I K I → K = B

theorem observe_all (x : Feasible A w D J S) :
    Feasible A (observe w J univ) D J S ∧ NoNeutral A (observe w J univ) D J S :=
  ⟨observe_feasible x _,fun _ t => agrees_univ.mp ((observe_tight x).mp t).2⟩

def FixedMax (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) (J : Selection p) (S : Selection r) : Prop :=
  ∀ K, Tight A w D B I K S → B ∆ J ⊆ B ∆ K → K = J

def Closed (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (I : Selection r) (J : Selection p) (S : Selection r) : Prop :=
  ∀ K T, Tight A w D B I K T → T ⊆ S → B ∆ J ⊆ B ∆ K → T = S

theorem after_iff (x : Feasible A w D B I) (y : Tight A w D B I J S) :
    Tight A (observe w J (B ∆ J)) D J S K T ↔
    Tight A w D B I K T ∧ T ⊆ S ∧ B ∆ J ⊆ B ∆ K := by
  rw [observe_tight (x.exchange y),agrees_diff]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨y.trans t,t.sub,h⟩
  · rintro ⟨t,sub,h⟩
    refine ⟨⟨t.basis,sub,?_⟩,h⟩
    have a := t.exactCost
    have b := y.exactCost
    unfold slack at *
    omega

theorem fixed_iff (x : Feasible A w D B I) (y : Tight A w D B I J S) :
    FixedMax A w D B I J S ↔ NoNeutral A (observe w J (B ∆ J)) D J S := by
  constructor
  · intro h K t
    obtain ⟨k,_,q⟩ := (after_iff x y).mp t
    exact h K k q
  · intro h K k q
    exact h K ((after_iff x y).mpr ⟨k,Subset.refl _,q⟩)

theorem closed_iff (x : Feasible A w D B I) (y : Tight A w D B I J S) :
    Closed A w D B I J S ↔ Exhausted A (observe w J (B ∆ J)) D J S := by
  constructor
  · intro h K T t
    obtain ⟨k,sub,q⟩ := (after_iff x y).mp t
    exact h K T k sub q
  · intro h K T k sub q
    exact h K T ((after_iff x y).mpr ⟨k,sub,q⟩)

theorem observe_marked (c : Fin p → ℤ) (B J : Selection p) :
    observe (markedCost c B) J (B ∆ J) = markedCost c J := by
  funext i
  by_cases a : i ∈ B <;> by_cases b : i ∈ J <;>
    simp [observe,markedCost,workCost,mark,Finset.mem_symmDiff,a,b]

theorem align_diff (B J : Selection p) : align J B (B ∆ J) = J := by
  ext i
  simp only [align,mem_union,mem_sdiff,mem_inter,Finset.mem_symmDiff]
  tauto

theorem marked_after (x : Feasible A (markedCost c B) D B I)
    (y : Tight A (markedCost c B) D B I J S) :
    Tight A (markedCost c J) D J S K T ↔
      Tight A (markedCost c B) D B I K T ∧ T ⊆ S ∧ B ∆ J ⊆ B ∆ K := by
  rw [← observe_marked c B J]
  exact after_iff x y

end NR15.Root
