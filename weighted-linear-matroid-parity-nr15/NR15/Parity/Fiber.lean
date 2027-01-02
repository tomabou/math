import NR15.Parity.Shade
import NR53.TieLabMidSegment
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Parity

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

open NR15.Height
variable {c₁ c₂ : I → I} {f : (I → F) →ₗ[F] (I → F)}
variable {T U : List I}


open NR53.Repair.Actual.Middle Finset

theorem Same.split (h : Same c₁ X []) (q : X.Nodup) (j : I) :
    (X.toFinset.filter fun i => c₁ i = j).card % 2 = 0 := by
  have t := h (fun i => if c₁ i = j then 1 else 0) (fun i k e => by rw [e])
  rw [weight,← List.sum_toFinset _ q,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at t
  have z : (weight (fun i => if c₁ i = j then 1 else 0) []) = 0 := by simp [weight]
  rw [z] at t
  omega

theorem subtotal (r : Layer F n) (X : Finset (Fin n)) (j : Fin n)
    (h : ∀ i ∈ X, r.top i = j) (e : X.card % 2 = 0) :
    ∑ i ∈ X, (r.old i - r.price i) ≤ 0 := by
  have u (i : Fin n) (t : i ∈ X) :
      r.old i - r.price i = (if i = j then 2*(r.hours j:ℤ) else 0) - r.hours j := by
    have a := h i t
    have b : r.hours i = r.hours j := r.equal _ _ ((congrArg r.top a).symm.trans (r.anchored i)).symm
    simp only [r.root,Phys.adjust,a,b,Fin.val_inj];split <;> omega
  rw [sum_congr rfl u,sum_sub_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
  split
  · rename_i z
    have b := card_pos.mpr (show X.Nonempty from ⟨j,z⟩)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (by omega) (by omega))
  · exact sub_nonpos.mpr (by positivity)

theorem cost (r : Layer F n) {L : List (Fin n)} (h : Same r.top L []) (e : L.Nodup) :
    weight r.old L ≤ weight r.price L := by
  apply sub_nonpos.mp
  rw [weight,weight,← List.sum_toFinset _ e,← List.sum_toFinset _ e,← sum_sub_distrib,
    ← sum_fiberwise_of_maps_to (s:=L.toFinset) (t:=univ)
      (fun i _ => mem_univ (r.top i))]
  apply sum_nonpos
  intro j _
  exact subtotal r _ j (fun _ u => (mem_filter.mp u).2) (h.split e j)


end NR15.Parity
