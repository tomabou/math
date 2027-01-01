import GeneralMatching.Bits.Timing
import GeneralMatching.Bits.Invariance
import GeneralMatching.Bits.Certificate
import GeneralMatching.Bits.Length

/-!
# 一般グラフの重み付きマッチングを強多項式時間で解く

一つのプログラム P を固定して、全入力について同じ実行の出力、
所要操作数、算術記録を扱う。長さの評価だけが有理入力に限られる。
-/
namespace GM
open WM.Machine Fresh
noncomputable section

/-- 操作数は任意の実数重みで評価する。算術記録の順序は乱数の
有限接頭辞で決まる。有理入力での長さには添字計算や比較も含める。 -/
structure StronglyPolynomial {f : Effect Memory Input Output}
    (ε C : ℝ) (K : ℕ) (P : Cmd ℝ f) : Prop where
  execution : Guarantee ε C P
  edgeBound : ∀ (G : Graph) (s : Scratch) (a b : Stream),
    (P.run G.input (state s a b)).time^10 ≤ K*(G.m+1)^21
  trace : ∀ (G : Graph) (s : Scratch) (a b : Stream),
    let L := P.trace G.input (state s a b)
    L.length ≤ 3 * (P.run G.input (state s a b)).time ∧
    L = P.trace G.input (state default
      (streamOf (Fresh.cut (perfectSide G) a)) (streamOf (Fresh.cut (freeSide G) b)))
  intermediate : Bits.LengthBound K P
  output : ∀ (G : Bits.RationalGraph) (s : Scratch) (a b : Stream),
    let y := (P.run (Bits.embed G).input (state s a b)).val.1
    ∃ z : Bits.RationalOutput, Bits.liftAnswers z = y ∧ Bits.CorrectQ G z ∧
      Bits.outputBits z ≤ 4 * Bits.inputBits G

/-- 固定した任意の ε > 0 に対し、入力より先にアルゴリズムと定数を選ぶ。
全乱数列で停止し、二つの目的を厳密に解く。期待操作数と全経路の操作数の
上界に加え、有理入力での各中間値とその総ビット長を同時に保証する。 -/
theorem main {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : WM.Near.Plan) (H : ℕ) (C : ℝ) (K : ℕ),
      0 < C ∧ 0 < K ∧ StronglyPolynomial ε C K (program p H) := by
  obtain ⟨p,H,C,D,hC,valid,⟨_,tuned⟩,cost⟩ := Bits.tune ε hε
  refine ⟨p,H,C,Bits.constant D,hC,Bits.constant_pos _,valid,?_,?_,
    Bits.length_bound (Bits.certified p H) cost (program_trace tuned hε),?_⟩
  · intro G s a b
    have d : D ≤ Bits.constant D :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by unfold Bits.scale; positivity))
    exact (cost G s a b).trans (Nat.mul_le_mul_right _ d)
  · intro G s a b
    exact ⟨Cmd.trace_length _ _ _,program_trace_cut tuned hε G a b s⟩
  · intro G s a b
    obtain ⟨y,_,_,eq,correct,_⟩ := (valid (Bits.embed G)).1 a b s
    rw [eq]
    exact Bits.answer_bound correct

end
end GM
