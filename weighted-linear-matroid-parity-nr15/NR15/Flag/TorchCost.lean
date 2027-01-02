import NR15.Flag.TorchDelta
import NR15.Flag.RidgeSpan
/-! Total trial-generation cost. Every slot time is inspected once.
The nonconstant part is charged to ordered pairs of containing slots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {B : Plan F} (b : Certified x s E p₀ B)
    (sample : ∀ Z, φ (E (atDepth q c) Z) = Z (hub p₀ q))
local notation "want₀" => ((B,q.val,c) : Want F)
local notation "row₀" => (scanAt want₀)

namespace Certified

theorem sum_time {Y : Type} [AddCommMonoid Y] (x : Cabinet F) (f : ℕ → Y) :
    ∑ i ∈ range (Level.directory x).1, f i = ∑ r : Slot x, f (time r) := by
  have e : range (Level.directory x).1 = (univ : Finset (Slot x)).image time := by
    ext i
    exact ⟨fun m => by
      obtain ⟨r,w⟩ := covers x i (mem_range.mp m)
      exact mem_image.mpr ⟨_,mem_univ _,w⟩,fun h => by
        obtain ⟨r,_,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (time_bound r)⟩
  rw [e,sum_image (fun _ _ _ _ t => time_inj t)]

variable {L : ℕ}
include b
theorem effort_le :
    effort (want₀,time q₀) ≤ 2 * (if Above p₀ q q₀ then #(Body p₀ q₀) else 0) := by
  have h := (b.heavy q₀).names.card
  have w := (b.pale q₀).names.card
  have e := card_le_card (Fold.shrink p₀ q₀)
  by_cases y : Above p₀ q q₀
  · simp only [effort,ink,chalk,b.pair,(b.test (c:=c)).mpr y,reach,ite_eq_left y,
      Bool.true_and,↓reduceIte]
    split <;> omega
  have z := Bool.eq_false_iff.mpr (mt (b.test (c:=c)).mp y)
  simp [effort,ink,chalk,z,reach,y]

omit b in
theorem volume (e : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    (∑ r, if Above p₀ q r then #(Body p₀ r) else 0) ≤ #(Body p₀ q) * L := by
  rw [← sum_filter]
  let D := univ.filter (Above p₀ q)
  have h : ∑ r ∈ D, #(Body p₀ r) = ∑ i ∈ Body p₀ q, #(D.filter (fun r => i ∈ Body p₀ r)) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro r w
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp w).2.2]
  rw [h,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => (card_le_card (show (D.filter fun r => i ∈ Body p₀ r) ⊆
    Ridge.height p₀ i from fun _ w => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp w).2⟩)).trans (e i)

theorem total_le (e : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    total want₀ ≤ size B + 2 * (#(Body p₀ q) * L) := by
  unfold total
  change (∑ j ∈ range (size B), (effort (want₀,j) + 1)) ≤ _
  rw [b.length,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,add_comm,
    sum_time x]
  apply Nat.add_le_add_left
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (volume (q:=q) e))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => b.effort_le

end Certified
end NR15.Flag.Aux.Torch
