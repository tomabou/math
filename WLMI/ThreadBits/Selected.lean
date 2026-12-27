import WLMI.ThreadBits.PopLaw

/-! # Case analysis with an explicit typed source -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Model WLMI.Twin
variable {K X Y : Type} [Field K] [DecidableEq K] {C : Machine K} {k : ℕ}
    {I : Link X X} {J : Link Y Y} {a b c : Twin.Tree} {x : V}

theorem Laws.optRepr (L : Laws C) (I : Link X X) (u : Option X) (ha : C.safe k a x)
    (he : C.out a x = (Twin.opt I).repr u) (hb : u = none → C.safe k b x)
    (hc : ∀ y, u = some y → C.safe k c (.prod x (I.repr y))) :
    C.safe k (.option a b c) x := by
  apply L.option ha
  · rw [he]
    cases u with
    | none => exact fun _ => hb rfl
    | some y => intro h; cases h
  intro y hy
  rw [he] at hy
  cases u with
  | none => cases hy
  | some z =>
    change some (I.repr z) = some y at hy
    injection hy with h
    subst y
    exact hc z rfl

theorem Laws.sumRepr (L : Laws C) (I : Link X X) (J : Link Y Y) (u : X ⊕ Y)
    (ha : C.safe k a x) (he : C.out a x = (Twin.sum I J).repr u)
    (hb : ∀ y, u = .inl y → C.safe k b (.prod x (I.repr y)))
    (hc : ∀ y, u = .inr y → C.safe k c (.prod x (J.repr y))) :
    C.safe k (.sum a b c) x := by
  apply L.sum ha
  · intro y hy
    rw [he] at hy
    cases u with
    | inr z => cases hy
    | inl z =>
      change (Sum.inl (β:=V) (I.repr z)) = Sum.inl y at hy
      injection hy with h
      subst y
      exact hb z rfl
  · intro y hy
    rw [he] at hy
    cases u with
    | inl z => cases hy
    | inr z =>
      change (Sum.inr (α:=V) (J.repr z)) = Sum.inr y at hy
      injection hy with h
      subst y
      exact hc z rfl

end WLMI.ThreadBits
end
