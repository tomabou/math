import Rank2.Probe.Start

/-! A fresh small station has nearly cubic total cost, even when its
whole initial reserve is spent. -/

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

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}

def price (D : ℝ) (q : ℕ) :=
  (100 + D*(6+Nat.log 2 q))*(width q:ℝ)^3

theorem size (q : ℕ) : gatherW q + 1 ≤ 100*width q^3 := by
  unfold gatherW matCost width
  ring_nf
  omega

theorem burn (hd : 0 < D₀) (Y Z : Memory q 1) :
    (gatherW q:ℝ) + (1 + Station.charge D₀ (1/2) Y Z) ≤ price D₀ q := by
  have hm : 1 ≤ (width q:ℝ) := by unfold width;push_cast;linarith
  have hw : (gatherW q:ℝ)+1 ≤ 100*(width q:ℝ)^3 := by exact_mod_cast size q
  have hx : (width q:ℝ)^(9/4+(1:ℝ)/2) ≤ (width q:ℝ)^3 := by
    rw [← Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hh : ((Y.potential-Z.potential:ℕ):ℝ) ≤ (width q:ℝ)*(5+Nat.log 2 q) := by
    norm_cast
    have he := Y.potential_le
    unfold width;ring_nf at *;omega
  have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg (width q:ℝ))
  have hs := mul_le_mul_of_nonneg_left (add_le_add hx ht) hd.le
  unfold Station.charge price
  rw [show (3:ℝ)/2+1/2 = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  linarith only [hw,hs]

omit [DecidableEq K] in
theorem single_iff {u : Line q → K} {M : Mid q K} {v : Line q → K} :
    Quiet M (replicateCol (Fin 1) u) v ↔ Quiet M (replicateCol Unit u) v := by
  constructor
  · intro h
    unfold Quiet Silent at *
    dsimp only at *
    ext i j
    exact congrFun (congrFun h i) 0
  · intro h
    unfold Quiet Silent at *
    dsimp only at *
    ext i j
    exact congrFun (congrFun h i) ()

end Lens
end Rank2.Local

