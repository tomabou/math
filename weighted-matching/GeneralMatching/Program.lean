import GeneralMatching.Walk.Works
import GeneralMatching.Driver.Loop
import GeneralMatching.Fresh.Guarantee

/-!
# 実数重みの一般マッチング

任意の正の ε に対して入力と乱数列によらないパラメータを一度選ぶ。
結果は完全マッチングの存否と最小費用解、および自由な最大重み解。
プログラムはグラフと作業領域と一ビット単位の乱数源を受け取る。
-/
namespace GM
noncomputable section

def augmentation : Finish.Augmenter := Driver.augmenter Walk.P.step Walk.works
def cleanup : Cleanup := augmentation.cleanup

/-- 主定理で用いるコスト付き疑似コード。 -/
def program (p : WM.Near.Plan) (H : ℕ) :=
  Fresh.P.program (cleanup.kernel p H)

end
end GM
