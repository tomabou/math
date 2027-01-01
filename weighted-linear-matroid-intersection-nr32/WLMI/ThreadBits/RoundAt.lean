import WLMI.ThreadBits.RoundLaw

/-! # Repeated calls with the typed state prescribed by a mirror -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Model WLMI.Twin
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K} {k n : ℕ}
    {I : Link X X} {J : Link Y Y} {G : Link Z Z}

theorem Laws.roundAt (L : Laws C)
    {W : Type} {H : Link W W}
    {a : Cmd K (X × W) Y} {f : Cmd K (X × Y) (Y ⊕ Z)}
    (hf : Program C.link (pair I J) (Twin.sum J G) f f)
    (x : X × W) (s : Y)
    (ha : Runs C k (tree a) ((pair I H).repr x) (J.repr s))
    (P : ℕ → Y → Prop) (hi : P n s)
    (hs : ∀ i, i < n → ∀ y, P (i+1) y →
      C.safe k (tree f) ((pair I J).repr (x.1,y)) ∧ ∀ z, (f.run (x.1,y)).1 = .inl z → P i z) :
    C.safe k (tree (.repeatUntil n a
      (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) f))) ((pair I H).repr x) := by
  refine L.round (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) hf) x s ha P hi ?_
  intro i hi y hy
  obtain ⟨hc,hw⟩ := hs i hi y hy
  refine ⟨?_,?_⟩
  · apply C.seq (C.free rfl)
    threadOut C
    exact hc
  · intro z he
    simp only [Cmd.run,addCost] at he
    exact hw z he

end WLMI.ThreadBits
end
