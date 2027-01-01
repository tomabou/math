import FastLDMI.Global.Spiral.Prepare

/-! # A uniform bound on executable calls with saved bases -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}


def block (D : ℕ) := overhead D + 10^19

theorem left_cost (s : 0 < n) (t : n ≤ N) (i₀ : i ≤ n) (p : 1 ≤ A)
    (r : n^2 ≤ u) (w : j+1024*n ≤ A*(10^18*u)) :
    overhead D*n + ((horizon n N+1)*(Logger.nextClock j (Logger.addition n)+1024*n)+200+30*i)
      ≤ A*block D*pitch N*u := by
  let x := A*u
  let y := pitch N*x
  have r₁ : n^2 ≤ x := r.trans (Nat.le_mul_of_pos_left _ p)
  have r₂ : n ≤ x := (Nat.le_self_pow (by decide) n).trans r₁
  have r₃ : x ≤ y := Nat.le_mul_of_pos_left _ (pitch_pos N)
  have r₄ : (n+1)^2 ≤ 4*x := by
    have z := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 2
    rw [mul_pow] at z
    omega
  have j₁ : Logger.nextClock j (Logger.addition n)+1024*n ≤ (10^18+5000)*x := by
    rw [Nat.mul_left_comm A] at w
    change _ ≤ 10^18*x at w
    unfold Logger.nextClock Logger.addition
    simp only [Clock.fields]
    omega
  have j₂ := Nat.mul_le_mul (horizon_le s t) j₁
  rw [Nat.mul_left_comm (pitch N)] at j₂
  have j₃ := Nat.mul_le_mul_left (overhead D) (r₂.trans r₃)
  change _ ≤ _*y at j₂ j₃
  rw [show A*block D*pitch N*u = overhead D*y+10^19*y from by
    unfold y x block;ring]
  omega

variable (q : Arithmetic ε) (f : ScaleFees) (d : 0 < D)

include d
theorem meter {data : Label (rows i) i} (h : Geometry (rows i) i n u data)
    (e : Equipment (rows i) i K) (j : ℕ) (p : 1 ≤ A) (t : n ≤ N) :
    let p₀ := q.driver h D e
    let v := q.vouchers (enlarged f A) n data.M
    let k := q.prices (enlarged f A) D n j
    overhead D*n + Logger.chargeFor p₀ v k (slack D n) N ≤
      A*block D*pitch N*bundle (q.common f D n) n data.M := by
  exact left_cost h.pos t h.pairs p (q.endpoints f h d).dim
    (fixed_rate q f d h p)

end
end FastLDMI.Global.Spiral
