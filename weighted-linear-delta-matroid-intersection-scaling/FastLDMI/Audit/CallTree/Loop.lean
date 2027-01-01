import FastLDMI.Audit.CallTree.Stage

/-! # Finite stage traces and their last route -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

def routeTest : Log E := instructions E [.load,.tag,.branch,.store]

theorem routeTest_eq : tally (routeTest E) = Clock.fields 1 1 1 := rfl

inductive Loop (w : Window) : StageArrows E where
  | stop {x y r a} (step : Stage E w x y r a) (done : r ≠ .again) :
      Loop w x y r (a ++ routeTest E)
  | next {x v y r a c} (step : Stage E w x v .again a) (tail : Loop w v y r c) :
      Loop w x y r (a ++ routeTest E ++ c)

variable {E} {r s : Route m} {w : Window}

theorem Loop.exists (h : E.Loop w x y r a) : ∃ l, Loop E w x y r l ∧ tally l = a := by
  induction h with
  | stop p q =>
    obtain ⟨_,g,rfl⟩ := Stage.exists p
    exact ⟨_,.stop g q,by rw [tally_append,routeTest_eq]⟩
  | next p _ ih =>
    obtain ⟨_,g,rfl⟩ := Stage.exists p
    obtain ⟨_,u,rfl⟩ := ih
    exact ⟨_,.next g u,by rw [tally_append,tally_append,routeTest_eq]⟩

theorem Loop.erase (h : Loop E w x y r i) : E.Loop w x y r (tally i) := by
  induction h with
  | stop p q =>
    rw [tally_append,routeTest_eq]
    exact .stop p.erase q
  | next p _ ih =>
    rw [tally_append,tally_append,routeTest_eq]
    exact .next p.erase ih

theorem Loop.unique (det : Deterministic E.op) (h : Loop E w x y r i)
    (g : Loop E w x v s j) : y = v ∧ r = s ∧ i = j := by
  induction h generalizing v s j with
  | stop h done =>
    cases g with
    | stop j =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique det j
      exact ⟨rfl,rfl,rfl⟩
    | next j _ => exact False.elim (done (h.unique det j).2.1)
  | next h _ ih =>
    cases g with
    | stop j done => exact False.elim (done (h.unique det j).2.1.symm)
    | next j tail =>
      obtain ⟨rfl,_,rfl⟩ := h.unique det j
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

end FastLDMI.CallTree
