import GeneralMatching.Alarm.Spread

/-! 一辺の登録。既に得た全ての上界を保ち、この辺の制約も覆う。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}

theorem endpoints (w : G.joins v e u) (l : seen F s (G.a e)) (r : seen F s (G.b e)) :
    seen F s v ∧ seen F s u :=
  w.elim (fun h => ⟨h.1 ▸ l,h.2 ▸ r⟩) (fun h => ⟨h.1 ▸ r,h.2 ▸ l⟩)

theorem Present.meet (p : Present n F G s a f q) (he : e ∈ G.E) (key : e < 2^n)
    (l : seen F s (G.a e)) (r : seen F s (G.b e)) :
    Present n F G s a f (put n q e (some (duel G a e))) := by
  refine ⟨p.built.put ..,?_,p.leaf⟩
  intro j hj x eq
  by_cases h : j = e
  · subst j; rw [put_self] at eq; exact ⟨he,l,r,Option.some.inj eq.symm⟩
  rw [put_other key hj h] at eq; exact p.pair j hj _ eq

theorem Charged.meet (h : Charged n F G s a f q i) (hi : i < 2^n) (key : e < 2^n) :
    Charged n F G s a f (put n q e (some (duel G a e))) i := by
  refine ⟨?_,h.leaf⟩
  intro l r ne
  by_cases t : i = e
  · subst i; exact put_self ..
  rw [put_other key hi t]; exact h.pair l r ne

theorem both (l : seen F s (G.a e)) (r : seen F s (G.b e)) :
    Charged n F G s a f (put n q e (some (duel G a e))) e :=
  ⟨fun _ _ _ => put_self ..,fun _ _ w _ no => (no (endpoints w l r).2).elim⟩

theorem Present.one (p : Present n F G s a f q) (he : e ∈ G.E) (w : G.joins v e u) (l : seen F s v) :
    Present n F G s a (Priority.reduce f u (gap G a e,e)) q := by
  refine ⟨p.built,p.pair,?_⟩
  intro j hj no c eq
  rw [Priority.reduce,Priority.assign] at eq
  split at eq
  · subst j
    rcases best_mem eq with old|new
    · exact p.leaf _ hj no _ old
    exact ⟨v,e,he,w,l,Option.some.inj new.symm⟩
  exact p.leaf _ hj no _ eq

theorem Charged.one (h : Charged n F G s a f q i) (u : ℕ) (c : Bid) :
    Charged n F G s a (Priority.reduce f u c) q i := by
  refine ⟨h.pair,?_⟩
  intro k j w l r
  have b := h.leaf _ _ w l r
  rw [Priority.reduce,Priority.assign]
  split
  · subst j; exact best_left b
  exact b

theorem single (w : G.joins v e u) (l : seen F s v) (r : ¬seen F s u) :
    Charged n F G s a (Priority.reduce f u (gap G a e,e)) q e := by
  refine ⟨fun x y _ => (r (endpoints w x y).2).elim,?_⟩
  intro k j b _ no
  have eq : j = u := by
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | rfl | exact (no l).elim
  subst j
  rw [Priority.reduce,Priority.assign,if_pos rfl]
  exact best_right ⟨_,rfl,le_rfl⟩

theorem neither (l : ¬seen F s (G.a e)) (r : ¬seen F s (G.b e)) :
    Charged n F G s a f q e :=
  ⟨fun x => (l x).elim, fun _ _ w o =>
    (w.left.elim (fun h => l (h.symm ▸ o)) (fun h => r (h.symm ▸ o))).elim⟩

end
end GM.Alarm

