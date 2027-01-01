import GeneralMatching.Bits.Invariance.Fresh
import GeneralMatching.Program

/-!
# 入力と使用する乱数ビットで算術記録が決まること

正しく選んだパラメータの下では、各正規化入力の解はその入力の辺だけを使う。
従って復元時に読むセルは全て前処理で書き込まれている。作業領域の初期値を
変えても、算術記録に現れる数とその順序は変わらない。
-/
namespace GM
open Fresh
noncomputable section
variable {p : WM.Near.Plan} {H : ℕ} {ε C : ℝ}

theorem program_trace_cells (u : Cleanup.Tuned cleanup p H ε C) (he : 0 < ε)
    (G : Graph) {a b a' b' : Fresh.Stream} (s t : Fresh.Scratch)
    (ha : Fresh.cells (perfectSide G) a = Fresh.cells (perfectSide G) a')
    (hb : Fresh.cells (freeSide G) b = Fresh.cells (freeSide G) b') :
    (program p H).trace G.input (state s a b) = (program p H).trace G.input (state t a' b') :=
  independent_trace (Fresh.certify u he (Fresh.norm G (cardBonus G.edges)))
    (Fresh.certify u he (Fresh.norm G ordinary)) s t ha hb

theorem program_trace (u : Cleanup.Tuned cleanup p H ε C) (he : 0 < ε)
    (G : Graph) (a b : Fresh.Stream) (s : Fresh.Scratch) :
    (program p H).trace G.input (state s a b) = (program p H).trace G.input (state default a b) :=
  program_trace_cells u he G s default rfl rfl

theorem program_trace_cut (u : Cleanup.Tuned cleanup p H ε C) (he : 0 < ε)
    (G : Graph) (a b : Fresh.Stream) (s : Fresh.Scratch) :
    (program p H).trace G.input (state s a b) =
      (program p H).trace G.input (state default
        (streamOf (Fresh.cut (perfectSide G) a)) (streamOf (Fresh.cut (freeSide G) b))) :=
  program_trace_cells u he G s default (cells_cut (perfectSide G) a).symm
    (cells_cut (freeSide G) b).symm

end
end GM

