import WLMI.NumberHeight.IndexProof
import WLMI.ThreadBits.Maps

/-! # One small operand in each sparse dot product, including stopped ones -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

def Valid (C : Machine K) (k : ℕ) (a : List V) := ∀ u ∈ a, C.small k u.snd

def Request (a : List V) (i j : ℕ) : V :=
  .prod (.stack a) (.prod (.nat i) (.nat j))

theorem timesNat (L : Laws C) (h : (C.out p x).natural ≤ 2^k)
    (hp : PivotBits.TraceCheck.plain p = true) (hq : PivotBits.TraceCheck.plain q = true) :
    C.safe k (.seq (.pair p q) (.atom .nmul)) x := by
  apply C.seq (C.pair (C.free hp) (C.free hq))
  rw [C.out_pair]
  exact L.numeric rfl ((Nat.min_le_left _ _).trans h)

theorem dot_step (L : Laws C) (hp : 0 < P) (x u y : V) (a us : List V)
    (i : ℕ) (hj : j ≤ 2^k) (hu : C.small k u.snd) :
    C.safe k (tree (dotStep (K:=K) hp).program)
      (.prod (.prod x (Request a i j)) (.prod u (.prod (.stack us) y))) := by
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.times rfl
  · repeat' first | exact C.free rfl | apply timesNat L _ rfl rfl | apply C.seq | apply C.pair
    threadOut C
    exact hj
  · threadOut C
    exact hu

end WLMI.ThreadBits.Indexing
