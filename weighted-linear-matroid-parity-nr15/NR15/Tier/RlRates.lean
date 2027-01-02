import NR15.Tier.RkTerms
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast.Rates
open Upper Segments
variable {δ : ℝ} {N n R r k v j u D bands m b a : ℕ}


/-- Ambient widths and the number of dark axes are bounded separately. -/
structure Sizes (N R n k r D bands : ℕ) : Prop where
  positive : 1 ≤ R
  small : R ≤ N
  axes : n ≤ N
  slots : k ≤ N
  lit : r ≤ R
  layers : D ≤ N
  count : bands ≤ 4*r+2

theorem initial_bound (e : 0 < δ) (m₀ : m ≤ 16*R) (b₀ : b ≤ 32*N) (p : 1 ≤ R)
    (small : R ≤ N) (j : ℕ) :
    (((b+1)*(m+1)+initialization m b:ℕ):ℝ) ≤ 100000000 * bill δ N R j := by
  have d : (b+1)*(m+1) ≤ 33*N*(17*R) :=
    Nat.mul_le_mul (by omega) (by omega)
  have g : (5*m+1)*(13*b+1) ≤ 81*R*(417*N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have l : logFactor (39*b+2) ≤ 1251*logFactor N :=
    logFactor_scale (show 39*b+2 ≤ 1250*N by omega)
  calc
    _ ≤ (((33*N*(17*R)+81*R*(417*N)*(1251*logFactor N)):ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add d (Nat.mul_le_mul g l))
    _ ≤ _ := by
      push_cast
      linarith only [rectangle_bound e N R j,line_bound e N R j,nn e N R j]

theorem tariff_bound (e : 0 < δ) (m₀ : m ≤ 16*R) (b₀ : b ≤ 32*N) (p : 1 ≤ R)
    (small : R ≤ N) (u₀ : u ≤ j) :
    tariff (9/4+δ) m b u ≤ rate δ N R j := by
  have d : ((8*m:ℕ):ℝ)*((b:ℝ)+1) ≤ 128*(R:ℝ)*(33*N) := by
    exact_mod_cast Nat.mul_le_mul (show 8*m ≤ 128*R by omega) (show b+1 ≤ 33*N by omega)
  unfold tariff audit rate
  linarith only [d,initial_bound e m₀ b₀ p small j,
    amount_bound e (show 4*m ≤ 64*R by omega) (show 64*b ≤ 2048*N by omega)
      (show 1+2*u ≤ 1+2*j by omega),
    linear_bound e m₀ b₀ small j,stake_bound e (show 64*b ≤ 2048*N by omega)
      (show u ≤ 1+2*j by omega) R,rectangle_bound e N R j,nn e N R j]

namespace Sizes

variable (d : Sizes N R n k r D bands)
include d

theorem height : r + 2*bands + 1 ≤ 16*R := by
  obtain ⟨a,b,c,e,f,g,h⟩ := d
  omega

theorem width : n+n+(2*bands+2*bands)+1 ≤ 32*N := by
  obtain ⟨a,b,c,e,f,g,h⟩ := d
  omega

theorem batch (e : 0 < δ) (j : ℕ) :
    batchTime n k r D ≤ rate δ N R j := by
  obtain ⟨p,s,a,b,c,g,_⟩ := d
  have y : (4*(r:ℝ)+3) ≤ 7*R := by exact_mod_cast (show 4*r+3 ≤ 7*R by omega)
  have z : (n:ℝ)+k+1 ≤ 3*N := by exact_mod_cast (show n+k+1 ≤ 3*N by omega)
  have v : logTime k + logTime D ≤ 2*(logFactor N:ℝ) := by
    rw [two_mul]
    exact add_le_add (Nat.cast_le.mpr (logFactor_mono b)) (Nat.cast_le.mpr (logFactor_mono g))
  unfold batchTime cycleTime logTime rate
  have q := mul_le_mul y (mul_le_mul z v (by unfold logTime;positivity) (by positivity))
    (by unfold logTime;positivity) (by positivity)
  unfold logTime at q
  linarith only [q,line_bound e N R j,nn e N R j]

theorem trial (e : 0 < δ) (u₀ : u ≤ j) :
    trialTime δ n k r D bands u ≤ rate δ N R j :=
  max_le (d.batch e _) (tariff_bound e d.height d.width d.positive d.small u₀)

end Sizes
end NR53.Recovery.Mid.Fir.Fast.Rates
