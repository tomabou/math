import GeneralMatching.Problem
import WeightedMatching.EntryTime
import WeightedMatching.Scalar

/-!
# §1　最大化の二回の実行から二つの解を返す

`Code` は値を表す関数で添字付けされた命令の構文木である。
`Code.value` は実行結果とその関数の一致を証明し、`Code.time` は
同じ実行の第二射影を取る。任意の関数や料金をプログラム化する命令はない。
-/

namespace GM
open WM (src dst number wt total)
open WM.Machine WM.Machine.Code
noncomputable section

abbrev Objective := WM.Program.Config ℝ
abbrev score := @WM.Program.score ℝ _
def ordinary : Objective := (false, 0)
def cardBonus (E : Edges) : Objective := (true, WM.Algo.bonus E)

def checkSize (n : ℕ) (M : Edges) : Option Edges :=
  if decide (2*M.length = n) then some M else none

variable {G : Graph} {M : Edges}

theorem cardBonus_correct (h : Best G.edges (score (cardBonus G.edges)) M) :
    (checkSize G.n M = none ↔ ¬ ∃ P, Perfect G P) ∧
    (∀ P, checkSize G.n M = some P → Cheapest G P) := by
  have ht : ∀ P, Matching G.edges P →
      total (WM.Algo.adjusted (WM.Algo.bonus G.edges)) P ≤
      total (WM.Algo.adjusted (WM.Algo.bonus G.edges)) M := h.2
  have hs : ∀ P, Perfect G P → P.length ≤ M.length := by
    intro P hp
    exact le_of_not_gt fun hl =>
      (WM.Algo.bonus_strict (G := G.split) zero_lt_one h.1.split hp.toMatching.split hl).not_ge
        (ht P hp.toMatching)
  simp only [checkSize, decide_eq_true_eq]
  split
  · rename_i hlen
    have hm := h.1.perfect_iff.mpr hlen
    refine ⟨iff_of_false (by simp) (fun hno => hno ⟨M,hm⟩), ?_⟩
    intro P he
    cases he
    refine ⟨hm,fun P hp => ?_⟩
    have hx := ht P hp.toMatching
    have eq : P.length = M.length := by have := hp.size; omega
    rwa [WM.Algo.adjusted_sum, WM.Algo.adjusted_sum, eq, sub_le_sub_iff_left] at hx
  · rename_i hlen
    refine ⟨iff_of_true rfl ?_,fun _ he => by cases he⟩
    rintro ⟨P,hp⟩
    have := hs P hp
    have := hp.size
    have := h.1.cap
    omega

abbrev Task (A : Type) := Objective × Input × A

namespace P

def checkSize : Code ℝ (fun i : ℕ × Edges => GM.checkSize i.1 i.2) :=
  .branch (((nat 2).binary arg.snd.len .mulI).binary arg.fst .eqI)
    (arg.snd.unary .some) (.atom .none)

theorem checkSize_time (n : ℕ) (l : Edges) :
    checkSize.time (n,l) ≤ 15*l.length+50 := by
  have ht := len_le (W := ℝ) (arg (Γ := ℕ × Edges)).snd (n,l)
  unfold checkSize
  scalar_time
  rw [nat_time]
  simp only [snd,arg,time_seq,time_atom,WM.Machine.Op.steps] at ht
  split <;> omega

end P
end
end GM
