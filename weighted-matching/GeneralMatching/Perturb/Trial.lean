import GeneralMatching.Perturb.Few

/-!
一試行の輸送結果から得られる性質。試行前に列挙順と係数 d を固定し、
制約の右辺だけを乱数に依存させる。失敗の条件付き期待損失までまとめる。
-/
namespace GM
open Coins Move
noncomputable section
variable {Q : Graph} {F : Tree} {G : Network} {K : Cycles} {R A : Nodes}
  {y : ℕ → ℝ} {L q : ℕ} {w : ℕ → ℕ} {d : Twin.Objective}
  {l : Draw Q → Twin.Clauses} {a : Draw Q → Twin.Result}

structure Trial (Q : Graph) (F : Tree) (G : Network) (K : Cycles) (R A : Nodes)
    (y : ℕ → ℝ) (L : ℕ) (w : ℕ → ℕ) (q : ℕ) (d : Twin.Objective)
    (l : Draw Q → Twin.Clauses) (a : Draw Q → Twin.Result) : Prop where
  base : Base F G K R A y
  size : Size F G q
  room : Directed.room (2*q) ≤ radius Q
  nodes : ∀ i ∈ A, i < 2*Q.n
  edges : ∀ e ∈ G.E, e < Q.m
  width : 0 < L
  positive : ∀ i ∈ F.R, 0 < w i
  target : Target F L w d
  rows : ∀ x, Rows F G (dyedCost F G R A Q.n (sample x)) (tint A y (sample x)) (l x)
  answers : ∀ x, Twin.Answer q d (l x) (a x)

namespace Trial
variable (h : Trial Q F G K R A y L w q d l a)
include h

theorem change (s : Draw Q) :
    let cost := dyedCost F G R A Q.n (sample s)
    let py := tint A y (sample s)
    let z := Twin.project (Twin.price (a s))
    ∃ x : ℕ → ℕ, Change F G K R cost py L w (inc z) (push F py (dec F z)) x ∧
      ∀ e ∈ outsideSet F G,
        Twin.read (a s) (edgeRow G.toEnds (slack F G.toEnds cost py) e) = x e := by
  obtain ⟨m,sol,read⟩ := (h.answers s).solves
  exact ⟨_,(h.base.draw h.nodes h.edges s).change h.target (h.rows s) sol h.width h.positive,
    fun _ he => read _ ((h.rows s).edge he)⟩

theorem snap (s : Draw Q) :
    Snapshot F G K R A Q.n (sample s)
      (observed F G R A y s (a s)).1 (observed F G R A y s (a s)).2 := by
  obtain ⟨x,hc,_⟩ := h.change s
  exact hc.snapshot

open scoped BigOperators in
theorem rare {X : Type} (result : Draw Q → Option (ℕ × X))
    (fail : ∀ s, result s = none → ¬ Independent (upper (h.snap s).keep.prune G.toEnds)
      (observed F G R A y s (a s)).2) :
    (𝔼 s, (Schedule.missed Q (result s):ℝ)) ≤ 1 :=
  h.base.rare h.nodes h.edges _ h.snap
    (Param.few h.size h.room h.rows h.answers) result fail

end Trial
end
end GM
