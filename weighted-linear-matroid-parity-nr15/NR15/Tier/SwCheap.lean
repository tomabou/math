import NR15.Tier.SwTone
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {Z Z' : List (Fin n)} {init : Fin n → ℤ}

open Spin.Deferred
variable {h g : Fin n → F} {e : Ext F (Fin n → F)}
local notation "dt" => dotProductEquiv F (Fin n)

variable {f : Ext F (Fin n → F)} {w t : ℤ}

def restrictRow (s : Fin n) (L : Set (Fin n)) (v : Fin n → F) (i : Fin n) :=
  if i ∈ L ∧ i ≠ s then v i else 0

theorem sample_restrict (h : OnAxes L e) :
    sample2 (axis F s) (restrictRow s L v) e = sample2 (axis F s) v e := by
  let c := dt (axis F s)
  have u : ∀ i ∈ L, dt (restrictRow s L v) (axis F i) =
      ((dt v) - v s • c) (axis F i) := by
    intro i p
    by_cases w : i = s <;>
      simp [c,dotProductEquiv_apply_apply,restrictRow,p,axis,w]
  change vac (cut _ (cut c e)) = vac (cut _ (cut c e))
  rw [(h.remove c).cut_eq u,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    CliffordAlgebra.contractLeft_contractLeft,smul_zero,sub_zero]

theorem sample_price (h : Exposure p (tones n a) w t e f)
    (low : ∀ i, v i ≠ 0 → l ≤ p i)
    (u : sample2 (axis F s) (shadeRow p (-l) v) f ≠ 0) :
    w = p s + l ∧ sample2 (axis F s) v e ≠ 0 := by
  have b := ((h.forget_side.cut_pair (axis_test p 0 s).priced).cut_pair
    (shadow (p:=p) (u:=-l) (z:=v) (fun i u => by have := low i u;omega))).scalar.2
  change sample2 (axis F s) (shadeRow p (-l) v) f =
    if -l + (-p s + w) = 0 then sample2 (axis F s) v e else 0 at b
  rw [b] at u
  split at u
  · exact ⟨by omega,u⟩
  contradiction

end NR15.Radius
