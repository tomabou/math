import LDMI.Compile

/-!
## 一様性
三つの寸法を決める前に命令木を一つ固定できる。
代表元を得るためだけに有理数体と寸法 (0,0,0) を使う。
全称変数を残したまま定義的等式を検査する。木が大きいため、同じ簡約を
二度行わずに済むよう、最後の一手で証明項 Eq.refl を組み立てる。
左右の木が定義的に一致するかどうかは、通常のカーネルの型検査で検証される。
-/
namespace LDMI

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
open Lean Elab Tactic Meta in
theorem commonControl :
    ∃ C : Control, ∀ (K W : Type) [Field K] [DecidableEq K] [Field W] [LinearOrder W]
        (n x y : ℕ), (program K W n x y).form = C := by
  refine ⟨(program ℚ ℚ 0 0 0).form, ?_⟩
  intro K W _ _ _ _ n x y
  run_tac
    closeMainGoalUsing `rfl fun t _ => do
      let some (_, lhs, _) := (← instantiateMVars t).eq? | throwError "expected equality"
      mkEqRefl lhs

end LDMI
