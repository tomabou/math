import WLMI.SetupHeight.GaussUpdate
import WLMI.ProductBits.TraceProducts

/-! # Actual recorded operand bounds for the fast generalized inverse -/
noncomputable section
namespace WLMI.GaussBits
open Height WLMI.TallBits Gauss Twin ProductBits
variable {m n r s u k L a d : ℕ}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem eliminated {P : Scheme ℚ (2*r) L} (hp : Supports P u k)
    (hk : width (2*r) u ≤ k) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r)
    (A : Mat ℚ m n) (ha : Table rational A u) :
    Runs k (tree (Gauss.eliminate P hr hm hn).code.program) (encoded A)
      (encoded ((Gauss.eliminate P hr hm hn).inv A)) := by
  let t := 2 ^ Nat.clog 2 r
  have ht : t ≤ 2*r := MM.padded_side (by decide) hr
  let Y := Gauss.resize t t A
  have hy : Table rational Y u := ha.resize t t
  have loc : PivotBits.Local Y Y := ⟨Y,id,id,.start,rfl⟩
  have core := (powered hp hk _ ht).runs ht hy loc
  exact ((GaussBits.resize A t t).seq core).seq (GaussBits.resize _ n m)

def price (F : MM.Family a a a (a+a+d)) (r u : ℕ) :=
  Ordinary.fee F.rule (2*r) (cap (2*r) u)

theorem enabled (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (r u : ℕ) :
    Supports (Gauss.scheme F ha (2*r)) u (price F r u) := by
  intro j hj hs A B hA hB
  refine ⟨?_,?_⟩
  · exact PivotBits.TraceCheck.OK.mono (Ordinary.scheme F ha (2*r) hj hs (X:=A) (Y:=B)
      (u:=cap (2*r) u) (.inl hA)) (Ordinary.fee_mono F.rule hs le_rfl)
  · have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' F.large
    have h₁ := Nat.le_pow_clog hb j
    let z : MM.Areas a a a (a+a+d) := ⟨by omega,by omega,by omega⟩
    exact build_out (F.product z _ h₁ h₁ h₁)
      (Proofs.WLMI.MM.Family.product eqQ F z _ h₁ h₁ h₁) (A,B)

theorem run_fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r)
    (hm : m ≤ r) (hn : n ≤ r) {X : Tab ℚ m n} (hx : Table rational (Matrix.of X) u) :
    Runs (price F r u) (tree (Gauss.fast (K:=ℚ) F ha hr hm hn).code.program) (encoded X)
      (encoded ((Gauss.fast F ha hr hm hn).inv (Matrix.of X))) := by
  exact eliminated (enabled F ha r u) (by unfold price Ordinary.fee cap; omega)
    hr hm hn (Matrix.of X) hx

theorem fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r)
    (hm : m ≤ r) (hn : n ≤ r) {X : Tab ℚ m n} (hx : Table rational (Matrix.of X) u) :
    charged (price F r u) (tree (Gauss.fast (K:=ℚ) F ha hr hm hn).code.program) (encoded X) :=
  (run_fast F ha hr hm hn hx).check

end WLMI.GaussBits
end
