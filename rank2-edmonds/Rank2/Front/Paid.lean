import Rank2.Front.Price
/-! An unsuccessful new source and a discarded old source
can both be charged to the same request. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}


theorem allowance_le (hc : Licensed a₀ ρ) (t : Trail m) :
    allowance m k ρ t ≤ budget m k ρ + ((k^2:ℕ):ℝ)*budget m k ρ := by
  unfold allowance
  rw [add_mul,one_mul,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left ..)) (budget_nn hc))

theorem solo_fee (hc : Licensed a₀ ρ) (u : Cover m) (hi : i ∉ G)
    (hu : i ∉ u₁.held) (hf : Solo k B D₂ l i u₁.tasks.skip f) (t : Trail m) :
    charge k ρ u G u₁ + allowance m k ρ t + (due k ρ u i + Lens.fixW m ρ.sort) + 84*m ≤
      charge k ρ u (insert i G) (u₁.pay f) := by
  have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k^2)) (budget_nn hc)
  unfold charge requestCost
  rw [expandBase _ hi,Roster.weight_solo hu hf.used,Roster.sum_pay hf.count,Nat.cast_add,Nat.cast_one]
  linarith only [hb,allowance_le hc t,Nat.cast_nonneg (α:=ℝ) (joinW m k ρ)]

theorem pair_fee (hc : Licensed a₀ ρ) (u : Cover m) (hi : i ∉ G)
    (hu : i ∉ u₁.held) (hj : j ∈ u₁.held) (hf : Linked k B D₂ l i j f)
    (t : Trail m) :
    charge k ρ u G u₁ + allowance m k ρ t + joinW m k ρ + 84*m ≤
      charge k ρ u (insert i G) (u₁.pay f) := by
  have hr : (u₁.weight k:ℝ) ≤ ((u₁.pay f).weight k:ℝ) + ((k^2:ℕ):ℝ) := by
    exact_mod_cast Roster.weight_paired hu hj hf.2.1 k
  have he := mul_le_mul_of_nonneg_right hr (budget_nn hc)
  unfold charge requestCost
  rw [expandBase _ hi,Roster.sum_pay hf.2.2.2,Nat.cast_add,Nat.cast_one]
  linarith only [he,due_nn hc u i,allowance_le hc t,Nat.cast_nonneg (α:=ℝ) (Lens.fixW m ρ.sort)]

end Round
end Rank2.Local
