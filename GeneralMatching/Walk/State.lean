import GeneralMatching.Walk.ArchiveCode

/-!
一回の探索のプログラム状態と仕様。World は正当性の証人であり、
プログラムが参照する値は全て Context と State の表およびリストにある。
-/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

abbrev Context := (ℕ × ℕ) × Files × Neighbours
abbrev Site := (Atlas × Tags) × Cards × Rings
abbrev State := (ℝ × Site) × (Reals × Pool) × Log

/-- 変更後の表・履歴、再登録する節点番号、露出する部分木の表と根の番号。 -/
abbrev Change := (Site × Priority.Sheet × Log) × List ℕ × Rings × List ℕ

structure World where
  F : Tree
  K : Cycles
  s : Paint
  y : ℕ → ℝ
  g : ℕ → ℝ
  r : ℕ → ℕ

structure Resources (E : Context) (G : Network) : Prop where
  size : E.1.2 = G.V.card
  room : 4*E.1.2 ≤ 2^E.1.1
  small : Peel.Short E.1.1 G.E
  file : Records E.1.1 G E.2.1
  pairs : ∃ l, Spans G l
  neighbours : Adjacent E.1.1 G E.2.2

structure Foundation (E : Context) (G : Network) (d : ℕ) (τ : ℝ) (B : Site)
    (j : Log) (M : World) : Prop where
  scene : Scene M.F G M.K M.y M.s d
  ready : Alarm.Prepared E.1.1 M.F M.s M.y τ M.g M.r B.1.1 B.1.2 B.2.1
  history : Archive E.1.1 E.1.2 M.F M.K M.s B.2.2 j

structure Good (E : Context) (G : Network) (d : ℕ) (X : State) (M : World) : Prop
    extends Foundation E G d X.1.1 X.1.2 X.2.2 M where
  funds : ∃ a, Offset M.F M.s M.y X.1.1 a M.g ∧
    (∀ v ∈ M.F.leaves, Trie.price E.1.1 X.2.1.1 v = a v) ∧
    Supplied E.1.1 M.F G M.s M.y X.1.1 a M.g X.1.2.1.1 X.2.1.2

def atTime (X : State) (τ : ℝ) : State := ((τ,X.1.2),X.2)
def later (M : World) (δ : ℝ) : World := { M with y := Search.advance M.F M.s M.y δ }
def rank (E : Context) (G : Network) (X : State) (M : World) :=
  units E.1.1 M.F G M.s X.2.1.2.2.1

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}

theorem Good.advance (h : Good E G d X M) (step : Safe M.F G M.y M.s (τ-X.1.1)) :
    Good E G d (atTime X τ) (later M (τ-X.1.1)) := by
  let δ := τ-X.1.1
  have eq : X.1.1+δ = τ := add_sub_cancel ..
  obtain ⟨a,o,vals,paid⟩ := h.funds
  have card := h.ready.card.advance δ
  have funds := paid.advance δ
  have offset := o.advance δ
  rw [eq] at card funds offset
  exact ⟨⟨h.scene.advance step,{h.ready with card := card},h.history⟩,a,offset,vals,funds⟩

theorem Good.rank_limit (h : Good E G d X M) (u : Resources E G) :
    rank E G X M ≤ 14*2^E.1.1 := units_le h.ready.sm u.small

theorem Foundation.leaves (h : Foundation E G d τ B book M) (u : Resources E G) :
    M.F.leaves.card = E.1.2 := by rw [h.scene.leaves,u.size]

theorem Foundation.bound (h : Foundation E G d τ B book M) :
    M.F.R.card ≤ 4*E.1.2 :=
  (card_le_card (M.F.roots.trans h.history.space)).trans_eq (card_range _)

theorem Foundation.engine (h : Foundation E G d τ B book M) (u : Resources E G) {A : Reals}
    (values : ∀ v ∈ M.F.leaves, Trie.price E.1.1 A v = a v) :
    EngineOK E.1.1 M.F G M.K M.s M.y τ a M.g M.r E.2.1 B.1.1 B.1.2 B.2.1 A :=
  ⟨h.ready,h.scene.toDesign,u.small,u.file,values⟩

end
end GM.Walk

