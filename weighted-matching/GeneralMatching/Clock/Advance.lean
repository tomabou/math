import GeneralMatching.Clock.Prices

/-! 許される時刻まで双対価格を進める。交互森、指定辺、双対実行可能性を保存する。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {F H : Tree} {G : Network} {K L : Cycles} {y y' : ℕ → ℝ} {δ τ : ℝ} {M : List ℕ}


theorem Safe.slope (a : Safe F G y s δ) (h : Sound F G K y) (he : e ∈ G.E)
    (w : (upper F G.toEnds).joins i e j) (ne : i ≠ j) :
    stride s δ i + stride s δ j ≤ margin F G y e := by
  have pos := a.pos
  have gap := h.gap he
  rcases modes s i with hi|hi|hi <;> rcases modes s j with hj|hj|hj
  · rw [hi.up,hj.up,←two_mul]; exact a.meet _ he _ _ w hi hj ne
  · rw [hi.up,hj.down,add_neg_cancel]; exact gap
  · rw [hi.up,hj.still,add_zero]; exact a.grow _ he _ _ w hi hj
  · rw [hi.down,hj.up,neg_add_cancel]; exact gap
  · rw [hi.down,hj.down]; linarith
  · rw [hi.down,hj.still]; linarith
  · rw [hi.still,hj.up,zero_add]; exact a.grow _ he _ _ w.symm hj hi
  · rw [hi.still,hj.down]; linarith
  · rw [hi.still,hj.still,zero_add]; exact gap

theorem Safe.advance (a : Safe F G y s δ) (h : Sound F G K y) :
    Sound F G K (advance F s y δ) := by
  refine ⟨h.toDesign,⟨h.leaves,h.odd,?_,?_⟩,?_⟩
  · intro i hi
    have v := h.dual.sign i hi
    by_cases hr : i ∈ F.R
    · rw [advance_root hr]
      rcases modes s i with o|o|o
      · rw [o.up]; exact add_nonneg v a.pos
      · rw [o.down,←sub_eq_add_neg]; exact sub_nonneg.mpr (a.expand _ hr hi o)
      · rw [o.still,add_zero]; exact v
    rw [advance_below hr]; exact v
  · intro e he
    by_cases ext : External F G.toEnds e
    · have join : (upper F G.toEnds).joins (F.top (G.a e)) e (F.top (G.b e)) := .inl ⟨rfl,rfl⟩
      have le := a.slope h he join ext
      rw [advance_edge h.toDesign he join ext]
      exact add_le_of_le_sub_left le
    rw [advance_inside h.toDesign he ext]; exact h.dual.feasible _ he
  · intro e he
    rw [Tight,advance_inside h.toDesign (h.valid he) (h.internal he)]
    exact h.links_ok _ he

theorem preserve (h : Design F G K) (w : Arc (board F G y) i e j)
    (eq : stride s δ i + stride s δ j = 0) :
    e ∈ (board F G (advance F s y δ)).E := by
  obtain ⟨he,ht⟩ := mem_board.mp w.mem
  refine mem_board.mpr ⟨he,?_⟩
  rw [Tight,advance_edge h he w.edge w.ne,eq,add_zero]
  exact ht

theorem Scene.advance (h : Scene F G K y s d) (a : Safe F G y s δ) :
    Scene F G K (advance F s y δ) s d := by
  refine ⟨a.advance h.toSound,h.legal.edges rfl rfl ?_ ?_⟩
  · intro i hi e he
    cases f : (s i).2 with
    | none =>
      have eq : s i = waitFor e := Prod.ext he f
      obtain ⟨j,v,w⟩ := h.legal.wait _ hi _ eq
      have x : Far s i := far_iff.mpr ⟨_,eq⟩
      have z : Far s j := far_iff.mpr ⟨_,w⟩
      exact preserve h.toDesign v (by rw [x.still,z.still,zero_add])
    | some g =>
      have eq : s i = fork e g := Prod.ext he f
      obtain ⟨j,k,w⟩ := h.legal.pair _ hi _ _ eq
      exact preserve h.toDesign w.leave (by rw [w.inner.down,w.parent.up,neg_add_cancel])
  · intro j hj e f eq
    obtain ⟨i,k,w⟩ := h.legal.pair _ hj _ _ eq
    exact preserve h.toDesign w.enter (by rw [w.outer.up,w.inner.down,add_neg_cancel])

theorem make_arc (h : Design F G K) (he : e ∈ G.E)
    (w : (upper F G.toEnds).joins i e j) (ne : i ≠ j)
    (eq : stride s δ i + stride s δ j = margin F G y e) :
    Arc (board F G (advance F s y δ)) i e j := by
  have sides := h.upper _ he
  have a : i ∈ F.R ∧ j ∈ F.R := by
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sides
    · exact sides.symm
  refine ⟨a.1,a.2,ne,mem_board.mpr ⟨he,?_⟩,w⟩
  rw [Tight,advance_edge h he w ne,eq,margin,slack,add_sub_cancel]

end
end GM.Search

