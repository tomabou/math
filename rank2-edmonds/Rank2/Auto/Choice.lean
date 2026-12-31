import Rank2.Auto.Control

/-! Size and index comparisons during online evaluation. The caller
supplies a scalar test. The non-selected branch is a closure. -/
set_option autoImplicit false
namespace Rank2.Online.EC
variable {A B : Wire} {a b c : ℕ}

@[macro_inline] def adjust {p q : Code A B} (e : EC p c a) (h : p = q) :
    EC q c a where
  run := e.run
  same := e.same
  ok := fun f _ _ hx => by rw [← h]; exact e.ok f hx

@[macro_inline] def control {p : Code A B} (e : EC p c a) : EC p c (a+1) where
  run f x := tick (e.run f x) 32
  same := fun f g x => Same.tick (e.same f g x) 32
  ok := fun f _ _ hx => (e.ok f hx).tick (by decide)

@[macro_inline] def branchD {t : Prop} [Decidable t] {p : t → Code A B}
    {q : ¬t → Code A B} (l : ∀ h, EC (p h) c a) (r : ∀ h, EC (q h) c b) :
    EC (dite t p q) c (max a b+1) where
  run h x := if e : t then Online.tick ((l e).run h x) 32 else Online.tick ((r e).run h x) 32
  ok := by
    intro K _ _ N h x y hx
    by_cases ht : t
    · rw [dite_eq_left ht,dite_eq_left ht]
      exact (((l ht).up (le_max_left a b)).ok h hx).tick (by decide)
    · rw [dite_eq_right ht,dite_eq_right ht]
      exact (((r ht).up (le_max_right a b)).ok h hx).tick (by decide)
  same := by
    intro K _ _ h g x
    by_cases ht : t
    · simp only [dite_eq_left ht]
      exact ((l ht).same h g x).tick 32
    · simp only [dite_eq_right ht]
      exact ((r ht).same h g x).tick 32

@[macro_inline] def branchI {t : Prop} [Decidable t] {p q : Code A B}
    (l : Unit → EC p c a) (r : Unit → EC q c b) : EC (ite t p q) c (max a b+1) where
  run h x := if t then Online.tick ((l ()).run h x) 32 else Online.tick ((r ()).run h x) 32
  ok := by
    intro K _ _ N h x y hx
    by_cases ht : t
    · rw [ite_eq_left ht,ite_eq_left ht]
      exact (((l ()).up (le_max_left a b)).ok h hx).tick (by decide)
    · rw [ite_eq_right ht,ite_eq_right ht]
      exact (((r ()).up (le_max_right a b)).ok h hx).tick (by decide)
  same := by
    intro K _ _ h g x
    by_cases ht : t
    · simp only [ite_eq_left ht]
      exact ((l ()).same h g x).tick 32
    · simp only [ite_eq_right ht]
      exact ((r ()).same h g x).tick 32

end Rank2.Online.EC
