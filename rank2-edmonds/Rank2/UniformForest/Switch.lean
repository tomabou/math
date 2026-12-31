import Rank2.UniformForest.Series

/-! Execute both alternatives under the actual height monitor.
Continuations don't carry a phantom representation of the component. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}


namespace Marks

@[macro_inline] def whenTrue {t : Bool} (l : t=true → Marks f view c b)
    (r : t≠true → Marks f view c b) : Marks f view c b where
  run h y := if hu : t then (l hu).run h y else (r hu).run h y
  ok := by
    intro K _ _ N h x y hx
    by_cases ht : t = true
    · rw [dite_eq_left ht]
      exact (l ht).ok h hx
    · rw [dite_eq_right ht]
      exact (r ht).ok h hx
  same := by
    intro K _ _ h g y
    by_cases ht : t = true
    · simp only [dite_eq_left ht]
      exact (l ht).same h g y
    · simp only [dite_eq_right ht]
      exact (r ht).same h g y

@[macro_inline] def byOption (z : Option β)
    (l : z=none → Marks f view c b)
    (r : ∀ i, z=some i → Marks f view c b) : Marks f view c b where
  run h y := match (generalizing:=false) he : z with
    | none => (l he).run h y
    | some i => (r i he).run h y
  ok := by
    intro K _ _ N h x y hx
    cases z with
    | none => exact (l rfl).ok h hx
    | some i => exact (r i rfl).ok h hx
  same := by
    intro K _ _ h g y
    cases z with
    | none => exact (l rfl).same h g y
    | some i => exact (r i rfl).same h g y

end Marks
end Rank2.UniformForest
