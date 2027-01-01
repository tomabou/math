import FastLDMI.Crossing.Width
import FastLDMI.Core.Advance

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Polar
open scoped symmDiff
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  {S : Chart T I K} {t : Finset T} {d : Finset I} {B : Mat (Axes T I) K} {a₀ : ℕ}
  {D H : Finset (Axes T I)} {E : Fin k → Event (Axes T I) K}

theorem axes_stable (S : Chart T I K) (t : Finset T) (d : Finset I) :
    Stable (plant S).mate (axes t d) := by
  rintro (x|x|x) <;> simp [plant,mate]

theorem pure_axes (g : Stable (plant S).mate H) (o : ∀ i ∈ H, (plant S).mate i ≠ i) :
    ∃ e, H = axes ∅ e := by
  apply (Arbor.paired S _).mp
  intro i h
  exact ⟨_,(g i).mp h,rfl,(o _ h).symm⟩

theorem strict (nn : S.nonneg) (c : ∀ e, S.tight ∅ e → e = ∅)
    (h : H.Nonempty) (g : Stable (plant S).mate H) (o : ∀ i ∈ H, (plant S).mate i ≠ i)
    (r : Reg S.mat H) : 0 < ∑ i ∈ H, (plant S).pay i := by
  obtain ⟨e,rfl⟩ := pure_axes g o
  have v : S.valid ∅ e := ⟨empty_subset _,r⟩
  have p : 0 < S.gap ∅ e := by
    refine (nn _ _ v).lt_of_ne ?_
    intro t; rw [c _ ⟨v,t.symm⟩,axes_empty] at h; simp at h
  change 0 < cost (plant S).pay _
  rw [pair_fee]
  simp only [Chart.gap,sum_empty,sub_zero] at p
  omega

theorem separate_before (nn : S.nonneg) (c : ∀ e, S.tight ∅ e → e = ∅)
    (v : S.tight t d) : Separates (plant S) (axes t d) (plant S).pay 1 := by
  refine ⟨axes_stable _ t d,v.1.2,by decide,fun H _ h g o r => strict nn c h g o r,?_⟩
  intro H b _ g o r
  obtain ⟨e,rfl⟩ := pure_axes g o
  rw [← axes_sdiff,sdiff_empty] at r
  have y := nn _ _ (show S.valid t (d \ e) from ⟨v.1.1,r⟩)
  have z := v.2
  rw [Chart.gap,sum_sdiff_eq_sub (axes_subset.mp b).2] at y
  rw [Chart.gap] at z
  change cost (plant S).pay _ < 1
  rw [pair_fee]; omega

theorem separate_after (nn : S.nonneg) (c : ∀ e, S.tight ∅ e → e = ∅)
    (v : S.Step t d B) (a₀ : ℕ) :
    Separates (plant (S.forward B t d a₀)) (axes t d) (fun i => -(plant S).pay i) 0 := by
  have r := v.pivot.reg v.alt v.newAlt
  refine ⟨axes_stable _ t d,?_,le_rfl,?_,?_⟩
  · change Reg B _
    rw [r]; simp
  · intro H b _ g o h
    obtain ⟨e,rfl⟩ := pure_axes g o
    have l : (S.forward B t d 0).valid ∅ e := ⟨empty_subset _,h⟩
    have y := v.next_nonneg nn 0 _ _ l
    have j : ∑ i ∈ e, LDMI.change d S.fee i = - ∑ i ∈ e, S.fee i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i h => if_pos ((axes_subset.mp b).2 h)
    simp only [Chart.gap,Chart.forward,sum_empty,sub_zero,Nat.cast_zero,ite_self,add_zero,j] at y
    rw [sum_neg_distrib]
    change 0 ≤ -cost (plant S).pay _
    rw [pair_fee]; omega
  intro H b h g o x
  have q : Reg S.mat H := by
    have f := (r _).mp x
    rwa [show axes t d ∆ (axes t d \ H) = H by ext; grind] at f
  rw [sum_neg_distrib]
  exact neg_lt_zero.mpr (strict nn c h g o q)


end
end FastLDMI.Crossing
