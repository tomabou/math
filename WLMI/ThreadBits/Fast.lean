import WLMI.ThreadBits.Update

/-! # Actual recorded operand bounds for the fast generalized inverse -/
noncomputable section
namespace WLMI.ThreadBits.Inverse
open Height Gauss Twin ProductBits
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
variable {m n r s u k L a d : ℕ}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem eliminated {P : Scheme K (2*r) L} (hp : Supports C P u k)
    (hk : width C (2*r) u ≤ k) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r)
    (A : Mat K m n) (ha : Table C.g A u) :
    Runs C k (tree (Gauss.eliminate P hr hm hn).code.program) (C.matrix A)
      (C.matrix ((Gauss.eliminate P hr hm hn).inv A)) := by
  let t := 2 ^ Nat.clog 2 r
  have ht : t ≤ 2*r := MM.padded_side (by decide) hr
  let Y := Gauss.resize t t A
  have hy : Table C.g Y u := ha.resize t t
  have loc : PivotBits.Local Y Y := ⟨Y,id,id,.start,rfl⟩
  have core := (powered hp hk _ ht).runs ht hy loc
  exact ((Inverse.resize C A t t).seq core).seq (Inverse.resize C _ n m)

variable (C)

def price (F : MM.Family a a a (a+a+d)) (r u : ℕ) :=
  Product.fee C F.rule (2*r) (cap C (2*r) u)

theorem enabled (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (r u : ℕ) :
    Supports C (Gauss.scheme F ha (2*r)) u (price C F r u) := by
  intro j hj hs A B hA hB
  refine ⟨?_,?_⟩
  · exact C.mono (Product.scheme C F ha (2*r) hj hs (X:=A) (Y:=B)
      (u:=cap C (2*r) u) (.inl hA)) (Product.fee_mono C F.rule hs le_rfl)
  · have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' F.large
    have h₁ := Nat.le_pow_clog hb j
    let z : MM.Areas a a a (a+a+d) := ⟨by omega,by omega,by omega⟩
    exact C.repr (p:=F.product z _ h₁ h₁ h₁)
      (Proofs.WLMI.MM.Family.product C.link F z _ h₁ h₁ h₁) (A,B)

theorem run_fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r)
    (hm : m ≤ r) (hn : n ≤ r) {X : Tab K m n} (hx : Table C.g (Matrix.of X) u) :
    Runs C (price C F r u) (tree (Gauss.fast (K:=K) F ha hr hm hn).code.program) (C.matrix X)
      (C.matrix ((Gauss.fast F ha hr hm hn).inv (Matrix.of X))) := by
  exact eliminated (enabled C F ha r u) (by unfold price Product.fee cap; omega)
    hr hm hn (Matrix.of X) hx

theorem fast (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r)
    (hm : m ≤ r) (hn : n ≤ r) {X : Tab K m n} (hx : Table C.g (Matrix.of X) u) :
    C.safe (price C F r u) (tree (Gauss.fast (K:=K) F ha hr hm hn).code.program) (C.matrix X) :=
  (run_fast C F ha hr hm hn hx).check

end WLMI.ThreadBits.Inverse
end
