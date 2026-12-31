import Rank2.UniformForest.Fragments

/-! A test on a physical bit, with logical branches indexed by an
arbitrary proposition. The proposition is never evaluated. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


@[macro_inline] def FF'.byTag {t : Prop} [Decidable t]
    {yes : t → Flow A V} {no : ¬t → Flow A V}
    (i : Bool) (hi : i=true ↔ t)
    (e : ∀ u, FF' (yes u) view c b) (f : ∀ u, FF' (no u) view c b) :
    FF' (dite t yes no) view c b where
  run h x := if hu : i=true then (e (hi.mp hu)).run h x else (f (mt hi.mpr hu)).run h x
  ok := by
    intro K _ _ N h a y ha
    by_cases hu : i=true
    · rw [dite_eq_left (hi.mp hu),dite_eq_left hu]
      exact (e (hi.mp hu)).ok h ha
    · rw [dite_eq_right (mt hi.mpr hu),dite_eq_right hu]
      exact (f (mt hi.mpr hu)).ok h ha
  same := by
    intro K _ _ h g x
    by_cases hu : i=true
    · simp only [dite_eq_left hu]
      exact (e (hi.mp hu)).same h g x
    · simp only [dite_eq_right hu]
      exact (f (mt hi.mpr hu)).same h g x

end Rank2.Online
