import GeneralMatching.Bits.Length.Measure

/-!
# 全乱数列、全作業領域に対する評価

実行の算術記録は `WM.Machine.Cmd.trace`。実数演算と自然数演算の
オペランドと結果、比較の両辺、配列の添字、反復のカウンタを含む。
符号長を測るためにだけ、作業領域を空にした実行を用いる。
-/
namespace GM.Bits
open WM.Machine Fresh
noncomputable section

variable {f : Effect Memory GM.Input Output} {p : Cmd ℝ f}
  {D : ℕ} {g : WM.Bits.Grade}

/-- 同じ入力と同じ二つの乱数列に対し、全作業領域に共通の有理数列で
実行記録を表す。各項と、出現回数を含めた列全体の符号長を評価する。 -/
def LengthBound (K : ℕ) (p : Cmd ℝ f) : Prop :=
  ∀ (H : RationalGraph) (a b : Stream),
    ∃ Z : List ℚ,
      (∀ s : Scratch,
        p.trace (embed H).input (state s a b) = Z.map (fun q : ℚ => (q:ℝ)) ∧
        Z.length ≤ 3 * p.time (embed H).input (state s a b)) ∧
      (∀ q ∈ Z, bitLength q ≤ K * (inputBits H+1)^19) ∧
      (Z.map bitLength).sum ≤ K * (inputBits H+1)^21

theorem length_bound (safe : WM.Bits.SafeM p .bot g)
    (time : ∀ (G : GM.Graph) (s : Scratch) (a b : Stream),
      (p.run G.input (state s a b)).time^10 ≤ D*(G.m+1)^21)
    (same : ∀ (G : GM.Graph) (a b : Stream) (s : Scratch),
      p.trace G.input (state s a b) = p.trace G.input (state default a b)) :
    LengthBound (constant D) p := by
  intro H a b
  obtain ⟨v,walk,_⟩ := safe (initial H) (embed H).input (state blank a b)
    ⟨input_ok H,state_ok _ _ _⟩
  have cost : (p.run (embed H).input (state blank a b)).time^10 ≤ D*(inputBits H+1)^21 :=
    (time _ blank a b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (edge_count H) 1) _))
  obtain ⟨Z,hZ,each,sum⟩ := uniform walk (initial_time H) cost (p.trace_length _ _)
  refine ⟨Z,?_,each,sum⟩
  intro s
  have eq := (same (embed H) a b s).trans ((same (embed H) a b blank).symm.trans hZ)
  have len := p.trace_length (embed H).input (state s a b)
  rw [eq,List.length_map] at len
  exact ⟨eq,len⟩

end
end GM.Bits
