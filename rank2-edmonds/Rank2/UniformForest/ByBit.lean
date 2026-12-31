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


@[macro_inline] def FF'.byBit {p' : Flow A V} {t : Prop} [Decidable t]
    (i : Bool) (hi : i=true ↔ t)
    (e : i=true → FF' p view c b) (f : i≠true → FF' p' view c b) :
    FF' (if t then p else p') view c b where
  run h x := if hu : i=true then (e hu).run h x else (f hu).run h x
  ok := by
    intro K _ _ N h a y ha
    by_cases hu : i=true
    · rw [ite_eq_left (hi.mp hu),dite_eq_left hu]
      exact (e hu).ok h ha
    · rw [ite_eq_right (mt hi.mpr hu),dite_eq_right hu]
      exact (f hu).ok h ha
  same := by
    intro K _ _ h g x
    by_cases hu : i=true
    · simp only [dite_eq_left hu]
      exact (e hu).same h g x
    · simp only [dite_eq_right hu]
      exact (f hu).same h g x

end Rank2.Online
