import NR15.Height.Rope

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
variable {g : ℕ → ℕ} {d : ℕ}

def track (κ : Archive F I) (g : ℕ → ℕ) (d : ℕ) (off : ℕ → ℤ) (p : I → ℤ) (t : ℕ) (i : I) : ℤ :=
  if h : t < d then
    if κ.zone (g t) i then localAt κ p (g t) i + off (g t)
    else track κ g d off p (t+1) i
  else localAt κ p (g (d-1)) i + off (g (d-1))
termination_by d-t

theorem track_in (e : t < d) (a : κ.zone (g t) i) :
    track κ g d off p t i = localAt κ p (g t) i + off (g t) := by
  rw [track,dite_eq_left e,ite_eq_left a]

theorem track_same (u : Kept κ.Known b₀ 0 α π p s P B)
    (h : κ.count = α.nodes) (z : Rope κ g d off) (e : t < d)
    (a : (κ.flags (g t)).1 ≠ (κ.axes i).val) :
    track κ g d off p (t+1) i = track κ g d off p t i := by
  by_cases b : κ.zone (g t) i
  · rw [track_in e b]
    by_cases c : t+1 < d
    · obtain ⟨r,v,y,w⟩ := (z.adj _ c).after u h b
      rw [track_in c y,local_step (z.ok t e) b,ite_eq_right a,z.wait t c,
        skip r v.le w]
      omega
    · rw [track,dite_eq_right c,show d-1=t by omega]
  · conv => rhs; rw [track,dite_eq_left e,ite_eq_right b]

theorem track_hit (u : Kept κ.Known true 0 α π p s P B)
    (h : κ.count = α.nodes) (z : Rope κ g d off) (e : t < d)
    (a : κ.col (g t) i ≠ 0) :
    Shear.hit (band κ off (g t)) (track κ g d off p t i) := by
  obtain ⟨f,w,y⟩ := (in_range u rfl (Ends.all h) (by omega) (Nat.zero_le _)
    (show g t < 0+α.nodes by have := z.ok _ e; omega)).active i a
  rw [track_in e f]
  apply Bool.and_eq_true_iff.mpr
  unfold band
  constructor <;> apply decide_eq_true <;> dsimp <;> omega


end NR15.Height
