import GeneralMatching.Walk.Discard

/-! 予約を取り出したとき、表から読める端点の向きに合わせて事象を分類する。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


def ReadyEdge (M : World) (G : Network) (e i j : ℕ) :=
  Arc (board M.F G M.y) i e j ∧
    ((Outer M.s i ∧ Far M.s j) ∨ (Far M.s i ∧ Outer M.s j) ∨ (Outer M.s i ∧ Outer M.s j))

theorem Due.node (a : Due E G X M (τ,.inl i)) (h : Good E G d X M) :
    let N := later M (τ-X.1.1)
    Good E G d (atTime X τ) N ∧ Unfold N.F N.y i ∧ Inner N.s i := by
  rcases a with ⟨e,_,eq,_⟩|⟨act,safe⟩
  · contradiction
  cases act with
  | expand hi hb inner =>
    exact ⟨h.advance safe,⟨hi,hb,open_zero hi inner (add_sub_cancel_left ..)⟩,inner⟩

theorem Due.edge (a : Due E G X M (τ,.inr e)) (h : Good E G d X M) (u : Resources E G) :
    let N := later M (τ-X.1.1)
    let p := tips E X e
    (p.1 = p.2 ∧ Stale E.1.1 M.F G X.2.1.2.2.1 (τ,.inr e)) ∨
      (Good E G d (atTime X τ) N ∧ ReadyEdge N G e p.1 p.2) := by
  rcases a with st|⟨act,safe⟩
  · refine .inl ⟨?_,st⟩
    obtain ⟨k,hk,eq,no,_⟩ := st
    have : e = k := Sum.inr.inj eq
    subst k
    simp only [h.tips u hk]
    exact not_not.mp no
  right
  refine ⟨h.advance safe,?_⟩
  cases act with
  | @grow i j e he w l r =>
    have arc := grow_arc (y:=M.y) h.scene.toDesign he w l r
      (add_sub_cancel_left X.1.1 (margin M.F G M.y e))
    simp only [h.tips u he]
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨arc,.inl ⟨l,r⟩⟩
    · exact ⟨arc.symm,.inr (.inl ⟨r,l⟩)⟩
  | @meet e he l r ext =>
    simp only [h.tips u he]
    exact ⟨meet_arc h.scene.toDesign he (.inl ⟨rfl,rfl⟩) l r ext
      (add_sub_cancel_left X.1.1 (margin M.F G M.y e / 2)),.inr (.inr ⟨l,r⟩)⟩

end
end GM.Walk
