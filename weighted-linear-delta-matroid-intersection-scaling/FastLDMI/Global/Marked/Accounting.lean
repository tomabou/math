import FastLDMI.Global.Marked.Loop

/-! # The telescoping reserve and the doubling charge -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Doubling

variable [DecidableEq K] {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
  {data₀ : Data (Fin n) I} {τ₁ : ℕ} {C : Cargo (Fin n) I K} {k j l p z : ℕ}
  {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
  {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
  {y₀ : Numeric.Face (Fin n) I K}
  {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}

def price (fee : ℕ) := 1024*(6*fee)

theorem paid (h : Budget c₀ data₀ N R τ τ₁ fee)
    {u₀ u₁ : ℕ} (a : p + u₁ ≤ u₀ + 6*fee*Doubling.allowance data₀.M q g k)
    (size : g ≤ q.goal) (width : 2*g ≤ data₀.M^2) :
    Doubling.overhead data₀ q g + p + Doubling.advance q g + u₁ ≤
      u₀ + price fee*(data₀.M*q.root+k) :=
  Doubling.single data₀.large (Nat.mul_pos (by decide : 0 < 6) h.pos) size width a

theorem pay_stop (h : Budget c₀ data₀ N R τ τ₁ fee)
    {u₀ u₁ : ℕ} (a : p + u₁ ≤ u₀ + 6*fee*Doubling.allowance data₀.M q 0 0) :
    Doubling.overhead data₀ q 0 + p + u₁ ≤
      u₀ + price fee*subtotal data₀.M (lastTry q) := by
  have b := paid h a (Nat.zero_le _) (by simp)
  simp only [subtotal,lastTry] at b ⊢
  omega

theorem pay_progress (h : Budget c₀ data₀ N R τ τ₁ fee)
    {u₀ u₁ u₂ : ℕ} {r : Report}
    (a : p + u₁ ≤ u₀ + 6*fee*Doubling.allowance data₀.M q g k)
    (b : j + u₂ ≤ u₁ + price fee*subtotal data₀.M r)
    (size : g ≤ q.goal) (width : 2*g ≤ data₀.M^2) :
    Doubling.overhead data₀ q g + p + Doubling.advance q g + j + u₂ ≤
      u₀ + price fee*subtotal data₀.M (addStep q k g r) := by
  have t := paid h a size width
  rw [Doubling.combine,Nat.mul_add]
  omega

theorem cap_next (h : Budget c₀ data₀ N R τ τ₁ fee) (width : 2*g ≤ data₀.M^2) (q : Cap) :
    (Chart.afterCap q g).goal ≤ data₀.M^2 := by
  unfold Chart.afterCap
  split
  · rw [Cap.double]; omega
  exact Nat.pow_pos data₀.large

theorem trans {Y Z : Store (Axes T I) K} (a : Global.Shift M X Y 0)
    (b : Global.Shift M Y Z 0) : Global.Shift M X Z 0 :=
  Meter.Shift.trans a b

end
end FastLDMI.Global.Marked
