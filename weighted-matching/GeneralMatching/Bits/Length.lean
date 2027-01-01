import GeneralMatching.Bits.Length.Trace
import GeneralMatching.Bits.Length.Answer

/-!
# 出力される二つの辺リストの長さ

非負整数を二進で d 桁とするとき、d−1 個の 1 と 0 一個の後に
その d 桁を置く。各辺に符号と列の継続を各一ビット、各列の末尾に
一ビット、完全解の存否に一ビットを用いる。
-/
namespace GM.Bits
noncomputable section

def listBits (P : WM.Edges ℚ) :=
  2*(P.length + (P.map WM.Bits.recordBits).sum)+1

def outputBits (b : RationalOutput) := 1 + b.1.elim 0 listBits + listBits b.2

variable {H : RationalGraph} {y : Output}

theorem MatchingQ.bits {P : WM.Edges ℚ} (h : MatchingQ H P) :
    listBits P + 1 ≤ 2*inputBits H := by
  have once : P.Nodup := (List.nodup_append.mp h.once).1.of_map WM.src
  have orig : H.edges.Nodup := H.numbered.of_map WM.number
  have len := h.up.length_le
  change (P.map WM.Bits.embedEdge).length ≤ (H.edges.map WM.Bits.embedEdge).length at len
  rw [List.length_map,List.length_map] at len
  have sum : (P.map WM.Bits.recordBits).sum ≤ (H.edges.map WM.Bits.recordBits).sum := by
    rw [← List.sum_toFinset _ once,← List.sum_toFinset _ orig]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ he => List.mem_toFinset.mpr (h.sub (List.mem_toFinset.mp he)))
      (fun _ _ _ => Nat.zero_le _)
  unfold listBits inputBits WM.Bits.digits
  omega

theorem CorrectQ.bits {b : RationalOutput} (h : CorrectQ H b) :
    outputBits b ≤ 4*inputBits H := by
  have m := h.2.2.1.bits
  unfold outputBits
  cases eq : b.1 with
  | none => simp only [Option.elim]; omega
  | some P =>
    have := (h.2.1 P eq).1.toMatchingQ.bits
    simp only [Option.elim]
    omega

theorem answer_bound (h : Correct (embed H) y) :
    ∃ b : RationalOutput, liftAnswers b = y ∧ CorrectQ H b ∧ outputBits b ≤ 4*inputBits H := by
  obtain ⟨b,e,q⟩ := rational_answers h
  exact ⟨b,e,q,q.bits⟩

end
end GM.Bits
