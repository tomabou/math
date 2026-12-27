import GeneralMatching.Fresh.Execute

/-!
# 一般入力での仕様

`run` は実行構文を評価して同時に値と時間を返す。乱数の参照範囲は
二つの前処理で決まる。平均はその範囲の全てのビット割当てにわたる。
第一項の答え、終了時の作業領域と有限操作数は、任意の乱数列と任意の
初期作業領域に対する一回の実行から得る。有限平均に用いる標準的な
実行との一致も、答えと操作数の両方について示す。
-/
namespace GM
open WM.Machine Fresh
open scoped BigOperators
noncomputable section

def Guarantee {f : Effect Fresh.Memory Input Output} (ε C : ℝ) (p : Cmd ℝ f) :=
  ∀ G : Graph,
    let run := fun t : Fresh.Prefixes G =>
      p.run G.input (state default (Fresh.streamOf t.1) (Fresh.streamOf t.2))
    (∀ (a b : Fresh.Stream) (s : Fresh.Scratch),
      let z := run (Fresh.cut (perfectSide G) a,Fresh.cut (freeSide G) b)
      ∃ (answer : Output) (s' : Fresh.Scratch) (ticks : ℕ),
        p.run G.input (state s a b) = ⟨(answer,state s' a b),ticks⟩ ∧
        Correct G answer ∧ (ticks : ℝ) ≤ C * rate (1+ε) G ∧
        (answer,ticks) = (z.val.1,z.time)) ∧
    (𝔼 t, ((run t).time : ℝ)) ≤ C * rate (1/2+ε) G

namespace Fresh

variable {X : Type} {K : Schedule.Kernel X Unit} {ε C : ℝ}

theorem combine (he : 0 < ε) (hc : 0 ≤ C)
    (cert : ∀ J, Normal J → Verified ε C K J) :
    Guarantee ε (max (coefficient C (1+ε)) (coefficient C (1/2+ε))) (P.program K) := by
  intro G
  have l : Verified ε C K (perfectSide G) := cert _ (norm G (cardBonus G.edges))
  have r : Verified ε C K (freeSide G) := cert _ (norm G ordinary)
  have left : (perfectSide G).n ≤ 2*G.n ∧ (perfectSide G).m ≤ 4*G.m :=
    small G (cardBonus G.edges)
  have right : (freeSide G).n ≤ 2*G.n ∧ (freeSide G).m ≤ 4*G.m := small G ordinary
  have checked (t : Fresh.Prefixes G) := execute l r default (streamOf t.1) (streamOf t.2)
  dsimp only
  refine ⟨?_,?_⟩
  · intro a b s
    obtain ⟨out,time⟩ := independent l r s default (cells_cut (perfectSide G) a).symm
      (cells_cut (freeSide G) b).symm
    obtain ⟨t,store⟩ := unchanged K G s a b
    let actual := (P.program K).run G.input (state s a b)
    have ok := execute l r s a b
    refine ⟨actual.val.1,t,actual.time,?_,ok.1,?_,Prod.ext out time⟩
    · exact congrArg₂ Run.mk (congrArg₂ Prod.mk rfl store) rfl
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_pos _ _).le)
    apply le_trans _ (combine_two hc (by linarith) left right)
    refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr ok.2) ?_
    push_cast
    exact add_le_add (add_le_add (add_le_add (l.path _) (r.path _)) le_rfl) le_rfl
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (rate_pos _ _).le)
    apply le_trans _ (combine_two hc (by linarith) left right)
    exact two_means
      (f:=fun t : Fresh.Prefixes G => ((P.program K).run G.input (state default (streamOf t.1) (streamOf t.2))).time)
      (g:=fun y => cost K (perfectSide G) (streamOf y))
      (h:=fun y => cost K (freeSide G) (streamOf y)) (fun t => (checked t).2) l.mean r.mean

end Fresh
end
end GM
