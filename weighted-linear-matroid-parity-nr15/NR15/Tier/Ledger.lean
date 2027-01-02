import NR15.Chart.Graph
import NR53.SheetResult
import NR53.CancelIdentities

/-! Ordinary exchange on the real axes, after restriction to a
single positive component. Common selected columns cancel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Ledger
open NR53 NR53.Phys NR53.Skew Finset Matrix Module Classical
open scoped symmDiff
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {J K : Selection p}
  {C : Chart.Form F p} {e : ↥J × Bool ≃ Fin r}

def leg (J : Selection p) (x : ↥J × Bool) := (x.1.val,x.2)
theorem leg_inj (J : Selection p) : Function.Injective (leg J) := by
  rintro ⟨i,a⟩ ⟨k,b⟩ t
  exact Prod.ext (Subtype.ext (Prod.mk.inj t).1) (Prod.mk.inj t).2

abbrev Rest (J K : Selection p) := ↥(J \ K : Selection p) × Bool
abbrev Same (J K : Selection p) := ↥(J ∩ K : Selection p) × Bool
def keep {J K : Selection p} (x : Rest J K) : ↥J × Bool :=
  (⟨x.1.val,(mem_sdiff.mp x.1.property).1⟩,x.2)
def together {J K : Selection p} (x : Same J K) : ↥J × Bool :=
  (⟨x.1.val,(mem_inter.mp x.1.property).1⟩,x.2)
def both (J K : Selection p) : Same J K ≃ Same K J where
  toFun x := (⟨x.1.val,mem_inter.mpr (mem_inter.mp x.1.property).symm⟩,x.2)
  invFun x := (⟨x.1.val,mem_inter.mpr (mem_inter.mp x.1.property).symm⟩,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def separate (J K : Selection p) : Rest J K ⊕ Same J K ≃ ↥J × Bool :=
  Equiv.ofBijective (Sum.elim keep together) (by
    constructor
    · rintro (x|x) (y|y) b
      · exact congrArg Sum.inl (leg_inj _ (congrArg (leg J) b))
      · have h : x.1.val = y.1.val := congrArg (fun x : ↥J × Bool => x.1.val) b
        exact ((mem_sdiff.mp x.1.property).2 (h.symm ▸ (mem_inter.mp y.1.property).2)).elim
      · have h : x.1.val = y.1.val := congrArg (fun x : ↥J × Bool => x.1.val) b
        exact ((mem_sdiff.mp y.1.property).2 (h ▸ (mem_inter.mp x.1.property).2)).elim
      · exact congrArg Sum.inr (leg_inj _ (congrArg (leg J) b))
    rintro ⟨⟨i,a⟩,b⟩
    by_cases e : i ∈ K
    · exact ⟨.inr (⟨i,mem_inter.mpr ⟨a,e⟩⟩,b),rfl⟩
    exact ⟨.inl (⟨i,mem_sdiff.mpr ⟨a,e⟩⟩,b),rfl⟩)

def turn (J K : Selection p) := Sum.elim (leg (J \ K)) (leg (K \ J))

theorem turn_inj (J K : Selection p) : Function.Injective (turn J K) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (leg_inj _ e)
  · have h : x.1.val = y.1.val := congrArg Prod.fst e
    exact ((mem_sdiff.mp x.1.property).2 (h.symm ▸ (mem_sdiff.mp y.1.property).1)).elim
  · have h : x.1.val = y.1.val := congrArg Prod.fst e
    exact ((mem_sdiff.mp y.1.property).2 (h ▸ (mem_sdiff.mp x.1.property).1)).elim
  exact congrArg Sum.inr (leg_inj _ e)

theorem turn_range (J K : Selection p) : Set.range (turn J K) = exchanged J K := by
  ext x
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact .inl i.1.property
    exact .inr i.1.property
  rintro (h|h)
  · exact ⟨.inl (⟨x.1,h⟩,x.2),rfl⟩
  exact ⟨.inr (⟨x.1,h⟩,x.2),rfl⟩

structure Standard (A : Mat F r p) (J : Selection p) (C : Chart.Form F p)
    (e : ↥J × Bool ≃ Fin r) : Prop where
  alt : Alt C
  same : ∀ i k, (i.1 ∈ J ↔ k.1 ∈ J) → C i k = 0
  unit : ∀ i, A.col (leg J i) = Pi.basisFun F (Fin r) (e i)
  entry : ∀ i k, k.1 ∉ J → A (e i) k = C (leg J i) k

namespace Standard
variable (b : Standard A J C e)
include b

def colOrder (J K : Selection p) : Rest K J ⊕ Same J K ≃ ↥K × Bool :=
  ((Equiv.refl _).sumCongr (both J K)).trans (separate K J)

theorem tests (K : Selection p) :
    NonsingularOn C (exchanged J K) ↔ CompletePairs A K := by
  let m := (separate J K).trans e
  have v (i : Same J K) : (selected A K).col (colOrder J K (.inr i)) =
      Pi.basisFun F (Fin r) (m (.inr i)) := b.unit (together i)
  let Y := (selected A K).submatrix (fun i => m (.inl i)) (fun j => colOrder J K (.inl j))
  have eq : biForm Y = C.submatrix (turn J K) (turn J K) := by
    ext (x|x) (y|y)
    · exact (b.same _ _ (iff_of_true (mem_sdiff.mp x.1.property).1 (mem_sdiff.mp y.1.property).1)).symm
    · exact b.entry (keep x) _ (mem_sdiff.mp y.1.property).2
    · change -Y y x = _
      have a : Y y x = C (turn J K (.inl y)) (turn J K (.inr x)) :=
        b.entry (keep y) _ (mem_sdiff.mp x.1.property).2
      rw [a,b.alt.entry,neg_neg]
      rfl
    exact (b.same _ _ (iff_of_false (mem_sdiff.mp x.1.property).2 (mem_sdiff.mp y.1.property).2)).symm
  rw [cancel_units m (colOrder J K) v]
  change _ ↔ Regular (biForm Y)
  rw [eq,range_regular,and_iff_right (turn_inj _ _),turn_range]

theorem valid : CompletePairs A J := by
  apply (b.tests J).mp
  intro x m _
  funext i
  exact m i (by simp [exchanged])

theorem at_axis (i : ↥J × Bool) (j : Chart.Axis p) (h : j.1 ∈ J) :
    A (e i) j = if j = leg J i then 1 else 0 := by
  let y : ↥J × Bool := (⟨j.1,h⟩,j.2)
  change A.col (leg J y) (e i) = if leg J y = leg J i then _ else _
  rw [b.unit,Pi.basisFun_apply,Pi.single_apply]
  simp only [Equiv.apply_eq_iff_eq,(leg_inj J).eq_iff,eq_comm]

theorem represents : Chart.Represents A J C := by
  intro x
  funext y
  obtain ⟨i,rfl⟩ := e.surjective y
  have m : (leg J i).1 ∈ J := i.1.property
  have l (j : Chart.Axis p) : A (e i) j * Chart.coeff J x (C *ᵥ x) j =
      (if j = leg J i then (C *ᵥ x) (leg J i) else 0) - C (leg J i) j * x j := by
    by_cases t : j.1 ∈ J
    · rw [b.at_axis i j t,b.same _ _ (iff_of_true m t),Chart.coeff,ite_eq_left t]
      split <;> simp_all
    have ne : j ≠ leg J i := by rintro rfl; contradiction
    rw [b.entry i j t,ite_eq_right ne,Chart.coeff,ite_eq_right t,mul_neg,zero_sub]
  change (∑ j, A (e i) j * Chart.coeff J x (C *ᵥ x) j) = 0
  simp only [l,sum_sub_distrib,sum_ite_eq',mem_univ]
  change (C *ᵥ x) (leg J i) - (C *ᵥ x) (leg J i) = 0
  rw [sub_self]

end Standard
end NR15.Tier.Ledger
