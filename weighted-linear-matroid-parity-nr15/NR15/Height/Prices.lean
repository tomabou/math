import NR15.Height.Bands

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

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
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}
variable {S : Finset ℕ} {off : ℕ → ℤ}
variable {J : Type} {C : Finset J} {pieces : J → Finset ℕ} {times : J → ℕ → ℤ}

def amount (κ : Archive F I) (i : I) (m : ℕ) :=
  if κ.zone m i then
    if (κ.flags m).1 = (κ.axes i).val then -lengthAt κ m else lengthAt κ m
  else 0

def localAt (κ : Archive F I) (q : I → ℤ) (m : ℕ) (i : I) :=
  q i + ∑ t ∈ Ico m κ.count, amount κ i t

def Ends (κ : Archive F I) (q : I → ℤ) (m : ℕ) (α : Structure I) (p : I → ℤ) :=
  ∀ i ∈ α.zone, localAt κ q (m+α.nodes) i = p i

theorem change (d : m ≤ n) (h : n ≤ κ.count) :
    localAt κ q m i = localAt κ q n i + ∑ t ∈ Ico m n, amount κ i t := by
  rw [localAt,localAt,← sum_Ico_consecutive _ d h]
  omega

theorem skip (d : m ≤ n) (h : n ≤ κ.count) (e : ∀ t, m ≤ t → t < n → ¬ κ.zone t i) :
    localAt κ q m i = localAt κ q n i := by
  rw [change d h,sum_eq_zero (fun t y => by
    obtain ⟨a,b⟩ := mem_Ico.mp y
    exact ite_eq_right (e t a b)),add_zero]

theorem local_step (d : m < κ.count) (e : κ.zone m i) :
    localAt κ q m i = localAt κ q (m+1) i +
      if (κ.flags m).1 = (κ.axes i).val then -lengthAt κ m else lengthAt κ m := by
  rw [change (Nat.le_succ _) d,Nat.Ico_succ_singleton,sum_singleton,amount,ite_eq_left e]


end NR15.Height
