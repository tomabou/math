import FastLDMI.Global.Join.Static

/-! # Uniform profile of the assembled driver and endpoint costs -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

namespace Arithmetic
variable (q : Arithmetic ε) (f : ScaleFees)

def coefficient (D N : ℕ) :=
  100000+7100100*q.exchange N+(f.move N+f.lift N)+f.observe N+q.lowPrice D N+
    meterRate (largeLimit N) (f.energy N)

def common (D N : ℕ) := slack D N + 7*q.coefficient f D N + 20000*(bits N+1)

theorem coefficient_ok (h : 0 < D) (s : f.Grows ε) :
    Series (q.coefficient f D) (ε+exponent D) := by
  have l : ε ≤ ε+exponent D := le_add_of_nonneg_right (Series.scale h).nonneg
  have x := (((q.exchange_ok.factor 7100100).initial 100000).together
    (s.move.together s.lift)).together s.observe
  exact ((x.extend l).together (q.low_ok h)).together ((Series.meter s.energy).extend l)

theorem common_ok (h : 0 < D) (s : f.Grows ε) :
    Series (q.common f D) (ε+exponent D) := by
  have a := ((Series.margin h).extend (le_add_of_nonneg_left s.move.nonneg)).together
    ((q.coefficient_ok f h s).factor 7)
  exact a.together (((Series.logarithm.constant 1).factor 20000).extend a.nonneg)

theorem endpoints {u : ℕ} {data : Label m i} (g : Geometry m i N u data)
    (h : 0 < D) : Rates N data.M (slack D N) (7*q.coefficient f D N)
      (installCost N) (extractCost N) (readCost i) (q.common f D N) := by
  have p := g.pos
  have r := g.pairs
  have l := Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) 2
  have a := Nat.mul_le_mul_right (bits N+1) l
  have b := Nat.le_mul_of_pos_right (N^2) (show 0 < bits N+1 by omega)
  have c := Nat.le_mul_of_pos_right (q.common f D N*N^2) data.large
  have e := Nat.mul_le_mul_right (N^2) (show 20000*(bits N+1) ≤ q.common f D N from
    Nat.le_add_left ..)
  have y : 20000*(N^2*(bits N+1)) ≤ q.common f D N*N^2*data.M := by
    convert e.trans c using 1
    ring
  have z : (N+1)^2*(bits N+1) ≤ 4*(N^2*(bits N+1)) := by
    convert a using 1
    ring
  have n := Nat.le_self_pow (by decide : 2 ≠ 0) N
  refine ⟨g.pos,data.large,g.size.height,slack_positive h p,?_,?_,?_,?_,?_⟩
  · unfold common; omega
  · unfold common; omega
  · unfold installCost; omega
  · unfold extractCost; rw [Nat.mul_assoc]; omega
  · unfold readCost; omega

end Arithmetic

end
end FastLDMI.Global
