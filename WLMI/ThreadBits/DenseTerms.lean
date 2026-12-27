import WLMI.ThreadBits.DenseCombine
import WLMI.ThreadBits.TransferCompiled
import WLMI.ThreadBits.Adaptive
import WLMI.ThreadBits.NearKit

/-! # Local estimates needed by the actual dense tower -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Flag.Tiers
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e U W R : ℕ}
    {O : Origin K (samples J) r} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

def densePrice (C : Machine K) (F : Sharp) (n : ℕ) :=
  Dense.fee C (a:=1000) (d:=251) F n

structure DenseTerms (C : Machine K) (O : Origin K (samples J) r) (F : Sharp)
    (M : MM.Shapes) (S : MM.Square) (j i : ℕ) : Prop where
  laws : Laws C
  roots : Roots C O i
  stride : Tiers.stride J ≤ j
  normalize : ∀ n, n ≤ i → densePrice C F n (heightAt C O i) ≤ j
  transfer : ∀ n, n ≤ i → Dense.charge C (densePrice C F n) (heightAt C O i) i ≤ j
  fitter : ∀ {n b} (hn : 0 < n) (hb : b ≤ 2*n) (hj : n+n+n ≤ 2^J) (hp : 0 < J),
    n ≤ i → FitsCode C j (Flag.fitter hn hb hj hp)
  digits : ∀ {n} (hn : 0 < n), n ≤ i → n+n+n ≤ 2^J → ∀ {d}, d ≤ 6 →
    SolvedDense C O j i (Flag.digits M S (policy J d) hn (Tiers.digits J) (samples J))

theorem capacity (hn : n ≤ i) : n+n ≤ 2^i := by
  cases i with
  | zero => simp_all
  | succ m => rw [pow_succ]; have := Tiers.m_exp m; omega

namespace DenseTerms

theorem margin (h : DenseTerms C O F M S j i) (d : ℕ) :
    (policy J d).margin ≤ j := by
  have hw := h.stride
  unfold Tiers.stride at hw
  simp only [policy]
  have := Nat.mul_le_mul_right (J+4) (show 100 - d*10 ≤ 100 by omega)
  omega

theorem error (h : DenseTerms C O F M S j i) (d : ℕ) :
    (policy J d).error ≤ j := by
  have hw := h.stride
  unfold Tiers.stride at hw
  simp only [policy]
  omega

theorem shift (h : DenseTerms C O F M S j i) (d : ℕ) : Tiers.q J d ≤ j := by
  have hw := h.stride
  unfold Tiers.stride at hw
  simp only [q,policy]
  have := Nat.mul_le_mul_right (J+4) (show 100 - d*10 ≤ 100 by omega)
  omega

end DenseTerms
end WLMI.ThreadBits
