import WLMI.ThreadBits.PopLaw

/-! # Repeated calls with the typed state prescribed by a mirror -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Model WLMI.Twin
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K} {k n : ℕ}
    {I : Link X X} {J : Link Y Y} {G : Link Z Z}

theorem Laws.round (L : Laws C)
    {a : Cmd K X Y} {f : Cmd K (X × Y) (Y ⊕ Z)}
    (hf : Program C.link (pair I J) (Twin.sum J G) f f)
    (x : X) (s : Y)
    (ha : Runs C k (tree a) (I.repr x) (J.repr s))
    (P : ℕ → Y → Prop) (hi : P n s)
    (hs : ∀ i, i < n → ∀ y, P (i+1) y →
      C.safe k (tree f) ((pair I J).repr (x,y)) ∧ ∀ z, (f.run (x,y)).1 = .inl z → P i z) :
    C.safe k (tree (.repeatUntil n a f)) (I.repr x) := by
  apply L.repeatUntil (fun j v => ∃ y, v = J.repr y ∧ P j y) ha.check
  · exact ⟨s,ha.value,hi⟩
  intro i h v hv
  obtain ⟨y,rfl,hy⟩ := hv
  obtain ⟨hc,hh⟩ := hs i h y hy
  refine ⟨hc,?_⟩
  intro w hw
  change (C.out (tree f) ((pair I J).repr (x,y))).out = .inl w at hw
  rw [L.run hf] at hw
  cases he : (f.run (x,y)).1 with
  | inl z =>
    rw [he] at hw
    change (Sum.inl (β:=V) (J.repr z)) = .inl w at hw
    injection hw with hw'
    exact ⟨z,hw'.symm,hh z he⟩
  | inr z => rw [he] at hw; cases hw

end WLMI.ThreadBits
end
