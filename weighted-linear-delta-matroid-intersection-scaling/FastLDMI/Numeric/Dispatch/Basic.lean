import FastLDMI.Numeric.Dispatch.Driver

/-!
# Number of numerical operations in the dispatcher

All arithmetic components are charged by their program clocks. This file
accounts for the remaining reference traffic, tags and physical call
overheads. Elapsed time inside the physical routines is the other clock
component.
-/

namespace FastLDMI.Numeric.Dispatch

open Scaling Machine

def cycles (ps : List Panel) := (ps.map fun p => p.events.length + 1).sum

namespace Engine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)
    (x y : Node t m X) (w : Window)

def tick := Prog.budget t m + 256*(E.n+1) + 200

theorem tick_low : 200 ≤ E.tick := by unfold tick; omega

theorem tick_budget : Prog.budget t m ≤ E.tick := by unfold tick; omega

theorem basic_count : (E.count x).ticks ≤ Prog.budget t m := by
  have := (Prog.count t).time_le (E.live x)
  unfold count eval Prog.budget
  dsimp only
  omega

theorem basic_zone : (E.classify (E.count x).out).ticks +
    (E.staying w (E.count y).out).ticks ≤ 256*(E.n+1) :=
  Prog.zone_time E.n _ _

theorem basic_next : (E.next w x y).ticks ≤ 2*E.tick := by
  have h := E.basic_zone x y w
  have old := E.basic_count x
  have now := E.basic_count y
  have retry : (eval retryCode (w.zone.high, (E.count x).out, (E.count y).out)).ticks ≤ 100 :=
    (retryCode.time_le _).trans (by decide)
  unfold next tick
  dsimp only
  split <;> dsimp only <;> omega

theorem basic_select : (E.select x).ticks ≤ Prog.budget t m := by
  apply Nat.le_trans ((Prog.selection t m).time_le _)
  unfold Prog.budget
  omega

theorem basic_normalize : (E.normalize x).ticks ≤ Prog.budget t m := by
  apply Nat.le_trans ((Prog.normalization t m).time_le _)
  unfold Prog.budget
  omega

variable {E x y w} {a c : Clock} {z : Zone} {P : Mask m} {ind : Bool}
    {cap : Option ℕ} {d : Fin m → ℕ} {r : Route m}

theorem Align.basic (p : E.Align x y a) : a.basic ≤ E.tick := by
  cases p
  simp only [alignClock,Clock.add_basic,Clock.fields,Clock.value,Clock.call,Clock.arity]
  have := E.basic_normalize x
  unfold tick
  omega

theorem Search.basic (p : E.Search z x y a) : a.basic ≤ 2*E.tick := by
  cases p with
  | go h al =>
    have := al.basic
    have k := Clock.call_le (searchRequest (t:=t) (m:=m) z) 0
    have lo := E.tick_low
    simp only [searchClock,Clock.add_basic,Clock.fields,Clock.call] at k ⊢
    omega

theorem Ask.basic (p : E.Ask P ind cap x y d a) : a.basic ≤ E.tick := by
  cases p with
  | @go _ _ u run =>
    have l : (limits x cap).ticks ≤ Prog.budget t m := by
      apply Nat.le_trans ((Prog.ceilings t m).time_le _)
      unfold Prog.budget
      omega
    have k := Clock.call_le (askCommand x P ind cap) u
    simp only [askClock,Clock.add_basic,Clock.fields,Clock.value]
    unfold tick
    omega

theorem Up.basic (p : E.Up P ind d x y a) : a.basic ≤ E.tick := by
  cases p with
  | @go _ _ u run =>
    have l : (results x d).ticks ≤ Prog.budget t m := by
      apply Nat.le_trans ((Prog.move t m).time_le _)
      unfold Prog.budget
      omega
    have k := Clock.call_le (upCommand x P ind d) u
    simp only [upClock,Clock.add_basic,Clock.fields,Clock.value]
    unfold tick
    omega

theorem Trial.basic (p : E.Trial z P x y d a) : a.basic ≤ 2*E.tick := by
  have lo := E.tick_low
  cases p with
  | unit =>
    have l : (eval (Prog.unitStep m) P).ticks ≤ Prog.budget t m := by
      apply Nat.le_trans ((Prog.unitStep m).time_le _)
      unfold Prog.budget
      omega
    simp only [Clock.add_basic,Clock.fields,Clock.value]
    have := E.tick_budget
    omega
  | small _ _ h | medium _ _ _ h =>
    have := h.basic
    simp [Clock.fields,Clock.call,Clock.arity]
    omega

theorem Common.basic (p : E.Common z P x y a) : a.basic ≤ 4*E.tick := by
  cases p with
  | go test up align =>
    have := test.basic
    have := up.basic
    have := align.basic
    simp only [Clock.add_basic]
    omega

theorem Individual.basic (p : E.Individual P x y a) : a.basic ≤ 4*E.tick := by
  cases p with
  | go test up _ align =>
    have := test.basic
    have := up.basic
    have := align.basic
    have := E.tick_low
    simp [Clock.call,Clock.arity]
    omega

theorem basic_selection (E : Engine t m I K X) (x : Node t m X) (p : ℕ) :
    (E.selectionClock x p).basic ≤ E.tick := by
  have := E.basic_select x
  simp only [selectionClock,Clock.fields,Clock.add_basic,Clock.value,Clock.call,Clock.arity,tick]
  omega

theorem Pick.basic (p : E.Pick z x y r a) : a.basic ≤ 5*E.tick := by
  cases p with
  | @special v p _ _ =>
    have := E.basic_selection ⟨x.tree,v⟩ p
    omega
  | @common v p _ _ _ _ h =>
    have := E.basic_selection ⟨x.tree,v⟩ p
    have := h.basic
    rw [Clock.add_basic]
    omega

theorem After.basic {i : Choice} (p : E.After z x i y r a) : a.basic ≤ 5*E.tick := by
  cases p with
  | cut | retry =>
    simp only [Clock.fields]
    have := E.tick_low
    omega
  | choose h => exact h.basic

theorem Stage.basic (p : E.Stage w x y r a) : a.basic ≤ 9*E.tick := by
  cases p with
  | @go v _ _ _ _ search after =>
    have := E.basic_next x v w
    have := search.basic
    have := after.basic
    simp only [Clock.add_basic,Clock.value]
    omega

theorem Opening.basic (p : E.Opening x y a) : a.basic ≤ E.tick := by
  have := E.basic_count x
  have := E.basic_zone x x (E.window x)
  cases p <;> simp [header,Clock.value,Clock.call,Clock.arity,Clock.fields,tick] <;> omega

theorem Finish.basic (p : E.Finish r x y a) : a.basic ≤ 5*E.tick := by
  have := E.tick_low
  cases p with
  | cut => simp [closing,Clock.call,Clock.arity,Clock.fields]; omega
  | special _ h =>
    have := h.basic
    simp [closing,Clock.call,Clock.arity,Clock.fields]
    omega

theorem basic_checks (E : Engine t m I K X) (x : Node t m X) :
    (E.checks x).basic ≤ E.tick := by
  have := E.basic_count x
  simp [checks,Clock.value,Clock.fields,tick]
  omega

end Engine
end FastLDMI.Numeric.Dispatch
