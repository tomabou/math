import FastLDMI.Global.Concrete.Places

/-! # Assertions at each weight refinement -/

namespace FastLDMI.Scaling.Driver
open Task
noncomputable section
namespace Shield
variable {X S : Type} {n W m k t : Nat} {P : Routines X S m}
  {c : Fin m → Int} {x : X} {u v : Stage X S m}

/-- The state returned by a successful initial digit call keeps the
completed table unchanged. -/
theorem boot_preserves {p : Pending X m} (h : boot P p u t) : u.1 = p := by
  obtain ⟨s,k,e,rfl,rfl⟩ := h
  rfl

theorem advance_preserves (h : advance P u v t) :
    v.1 = (advanceStage u).1 := by
  rcases h with ⟨a,_,_,⟨b,_,_,⟨rfl,rfl⟩,⟨s,_,_,rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  rfl

theorem Holds.step (h : Holds n W c u.1) (go : refining u = true)
    (r : advance P u v t) :
    Holds n W c v.1 ∧ u.1.2.1 = v.1.2.1 + v.1.2.1 := by
  obtain ⟨k,hk,l,e,a⟩ := h
  rw [advance_preserves r]
  cases k with
  | zero => simp [refining,e] at go
  | succ k =>
    simp only [advanceStage,e,power_half]
    refine ⟨⟨k,by omega,l,rfl,?_⟩,power_next k⟩
    intro i
    have b := a i
    rw [power_next] at b
    exact b.refine

/-- The digit execution with additional assertions. They carry no inputs,
cost or control information. Each use of halving is exact. -/
inductive Chain (n W : Nat) (c : Fin m → Int) (P : Routines X S m) :
    Task (Stage X S m) (Stage X S m) where
  | stop (u : Stage X S m) (h : Holds n W c u.1) (b : Bounded n W u.1)
      (e : refining u = false) :
      Chain n W c P u u ((refiningCode X S m).time u + 1)
  | step {u v z : Stage X S m} {k t : Nat}
      (h : Holds n W c u.1) (b : Bounded n W u.1) (e : refining u = true)
      (r : advance P u v k) (exactHalf : u.1.2.1 = v.1.2.1 + v.1.2.1)
      (l : Chain n W c P v z t) :
      Chain n W c P u z ((refiningCode X S m).time u + 1 + k + t)

theorem Chain.erase (s : Chain n W c P u v t) : digitLoop P u v t := by
  induction s with
  | stop _ _ _ e => exact .stop _ e
  | step _ _ e r _ _ ih => exact .step e r ih

theorem recheck (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (h : Holds n W c u.1) (r : digitLoop P u v t) : Chain n W c P u v t := by
  induction r with
  | stop u e => exact .stop u h (h.bounded hn hc) e
  | step e a _ ih =>
    obtain ⟨b,d⟩ := h.step e a
    exact .step h (h.bounded hn hc) e a d (ih b)

end Shield

end
end FastLDMI.Scaling.Driver
