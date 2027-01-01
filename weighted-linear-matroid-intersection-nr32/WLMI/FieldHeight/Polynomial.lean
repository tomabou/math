import WLMI.FieldHeight.Paths
import WLMI.Generator.StageTrials

/-!
# One input polynomial for every retained state of the three methods

The schedule is the actual scale used in the main range, including the
padding, the rank bound and the prime selected by the dimension compiler.
The degree of the polynomial is independent of the chosen scale constant.
-/
noncomputable section
namespace WLMI.FieldHeight
open Height Epilogue Skin.Final History
variable {r n R d l m N : ℕ}

def mixedCost (r n l : ℕ) := l*(1+1+(r*n+r*n)+1)+l

set_option maxHeartbeats 240000 in
theorem path_polynomials (hr : r ≤ m) (hn : Dummy.size r n ≤ m)
    (hR : R ≤ m) (hl : l ≤ m) (hd : d ≤ m) (hm : 1 ≤ m) :
    pathCost n r R (2*l) ≤ 695*m^5 ∧
    pathCost n r R (mixedCost r (Dummy.size r n) l) ≤ 695*m^5 ∧
    extCost d n r R l ≤ 695*m^5 := by
  have h1 := Nat.le_self_pow (by decide : 5 ≠ 0) m
  have h2 := Nat.pow_le_pow_right hm (by decide : 2 ≤ 5)
  have h3 := Nat.pow_le_pow_right hm (by decide : 3 ≤ 5)
  have h4 := Nat.pow_le_pow_right hm (by decide : 4 ≤ 5)
  refine ⟨?_,?_,?_⟩
  · apply le_trans (b:=inputBudget 1 (2*m) m m m 0 + 2*m)
    · unfold pathCost inputBudget inputPanel
      dsimp only
      gcongr
    · unfold inputBudget inputPanel
      dsimp only
      ring_nf
      omega
  · apply le_trans (b:=inputBudget 1 (mixedCost m m m) m m m 0 + mixedCost m m m)
    · unfold pathCost inputBudget inputPanel mixedCost
      dsimp only
      gcongr
    · unfold inputBudget inputPanel mixedCost
      dsimp only
      ring_nf
      omega
  · apply le_trans (b:=expanded m (inputBudget 1 m m m m (stepCost m+m) + m))
    · unfold extCost expanded inputBudget inputPanel stepCost coeffCost
      dsimp only
      gcongr
    · unfold expanded inputBudget inputPanel stepCost coeffCost
      dsimp only
      ring_nf
      omega

def scale (N : ℕ) := 578+4*beta N

private theorem sizes {r n l k t d b m : ℕ}
    (hr : 0 < r) (hrb : r ≤ b) (hn : n ≤ 578*b) (hk : k ≤ n)
    (hw : l+1 ≤ 2*t) (hd : d ≤ 2*l) (hm : m = 578*b + 4*t) :
    r ≤ m ∧ n ≤ m ∧ k ≤ m ∧ l ≤ m ∧ d ≤ m ∧ 1 ≤ m := by
  omega

theorem scheduled (h : Domain r n) (N : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    let t := 695*(scale N*inputBits A B w)^5
    pathCost n r (rank r) (2*width N n) ≤ t ∧
    pathCost n r (rank r) (mixedCost r (Dummy.size r n) (width N n)) ≤ t ∧
    extCost (Setup.degree (width N n)) n r (rank r) (width N n) ≤ t := by
  let b := inputBits A B w
  have hp : 0 < width N n := by unfold width Flag.Tiers.samples; omega
  have hd := Setup.degree_le hp
  have hl : LV.logR r ≤ 2*r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hu : r ≤ b := by unfold b inputBits; omega
  have hv : n ≤ b := by unfold b inputBits; omega
  have hh := h.extended
  have hn : Dummy.size r n ≤ 578*b :=
    (Dummy.size_le h.fit).trans (Nat.mul_le_mul_left _ hv)
  have hw : width N n + 1 ≤ 2*(beta N*b) := by
    apply (h.width_bound N).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hq : scale N*b = 578*b + 4*(beta N*b) := by unfold scale; ring
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := sizes h.pos hu hn hh.2 hw hd hq
  exact path_polynomials h₁ h₂ h₃ h₄ h₅ h₆

def chartBound (N b : ℕ) := 1390*(scale N)^5 * b^6

theorem chart {A B : Tab ℚ r n} {w : Fin n → ℚ} {x : ℚ}
    (h : Fraction (Source A B) m x) (hm : m ≤ 695*(scale N*inputBits A B w)^5) :
    WeightBits.Height x (chartBound N (inputBits A B w)) := by
  have hb : matrixBits A B+1 ≤ inputBits A B w := by unfold inputBits; omega
  apply (project h).mono
  exact (Nat.add_le_add (Nat.mul_le_mul hb hm) (Nat.mul_le_mul hb hm)).trans_eq
    (by unfold chartBound; ring)

end WLMI.FieldHeight
