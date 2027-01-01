import FastLDMI.Global.Cache.Cover

/-! # Uniform cost per step outside the compressed root solver -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


def baseline (q : Arithmetic ε) (N : ℕ) :=
  600*(pad N)^2 + (3600*(pad N)^2 + 2*lines (pad N) (rate q N))

def portion (q : Arithmetic ε) (N : ℕ) := baseline q N + 4*levy q N*pad N + 150

def annual (q : Arithmetic ε) (N : ℕ) := portion q N + pivotRate q N + 8*baseTax q N

theorem portion_series (q : Arithmetic ε) : Series (portion q) ε := by
  have s := (pad_series.logPow 2).extend q.valid.positive.le
  have t := (s.factor 600).together ((s.factor 3600).together ((lines_series q).factor 2))
  exact (t.together (((levy_series q).factor 4).right pad_series)).constant 150

theorem annual_series (q : Arithmetic ε) : Series (annual q) ε :=
  ((portion_series q).together (pivot_series q)).together ((baseTax_series q).factor 8)

variable (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀)


theorem base :
    let r := rig q K h
    r.overhead + bill r.device r.β r.R (r.height+r.M) 0 ≤ baseline q N*N^2 := by
  intro r
  unfold bill baseline
  rw [Nat.add_zero,Nat.add_mul,Nat.add_mul (3600*_)]
  apply Nat.add_le_add ((scalar h q K).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
  apply Nat.add_le_add
  · rw [Nat.mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (expanded h) _)
  · rw [Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 (common h q K)

theorem issue_bill (D : Passage.Device V W) (β R H : ℕ) :
    issue D β R H ≤ bill D β R H 0 := by
  unfold issue bill
  omega

theorem setup :
    (rig q K h).initialCost ≤ portion q N*N^2*d₀.M := by
  let r := rig q K h
  have a : r.overhead + issue r.device r.β r.R (r.height+r.M) ≤ baseline q N*N^2 := by
    exact (Nat.add_le_add le_rfl (issue_bill r.device r.β r.R (r.height+r.M))).trans
      (base q K h)
  unfold Rig.initialCost portion
  conv_rhs => simp only [Nat.add_mul]
  exact (Nat.add_le_add (a.trans (Nat.le_mul_of_pos_right _ d₀.large))
    (funds q K h)).trans (Nat.le_add_right ..)

theorem walk :
    (rig q K h).movement ≤ portion q N*N^2 := by
  have p : 1 ≤ 150*N^2 :=
    Nat.mul_pos (by decide) (Nat.pow_pos h.pos)
  unfold Rig.movement daily portion
  rw [← Nat.add_assoc]
  conv_rhs => simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (base q K h) (swing q K h)) p

theorem read :
    (rig q K h).readCost ≤ portion q N*N^2 := by
  exact (dollars h q K).trans (Nat.mul_le_mul_right _
    (by unfold portion baseline;omega))

end SizePlan

end
end FastLDMI.Global.Cache
