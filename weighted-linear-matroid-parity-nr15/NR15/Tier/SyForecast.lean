import NR15.Tier.SyLength
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F]

abbrev Forecast (F : Type) := Mem (Ticket F)

def leave (a : Ticket F) := time a.1 + a.2.2
def waiting (a : Ticket F) := a.2.1.1 < 3 ∧ 0 < a.2.2
def take (a : Ticket F) := step a.1 a.2.1 a.2.2
def feed (A : ArrayIn F) (n : ℕ) (a : Ticket F) :=
  if a.2.1.1 < 3 ∧ 0 < a.2.2 then ticket A (take a) n else a
def route (A : ArrayIn F) (s : State F) (n : ℕ) : Forecast F :=
  scan (ticket A s n) (fun _ a => feed A n a)

def enter (f : Forecast F) (t : ℕ) :=
  scan 0 (fun _ k => if (f k).2.1.1 < 3 ∧ 0 < (f k).2.2 ∧ leave (f k) ≤ t then k+1 else k) 5

def client (f : Forecast F) (t : ℕ) := f (enter f t)
def partialState (a : Ticket F) (t : ℕ) :=
  if time a.1 < t then step a.1 a.2.1 (t - time a.1) else a.1
def partialMode (a : Ticket F) (t : ℕ) :=
  if time a.1 < t then after a.2.1 else a.2.1

def Held (a : Ticket F) (t : ℕ) :=
  time a.1 ≤ t ∧ (time a.1 < t → waiting a ∧ t < leave a)

structure Trail (f : Forecast F) (t k : ℕ) : Prop where
  bound : k ≤ 5
  before : ∀ i < k, waiting (f i) ∧ leave (f i) ≤ t
  here : Held (f k) t

variable {f : Forecast F}

theorem Trail.slot (a : Trail f t k) :
    enter f t = k := by
  let b := fun (_ : ℕ) j =>
    if (f j).2.1.1 < 3 ∧ 0 < (f j).2.2 ∧ leave (f j) ≤ t then j+1 else j
  have w : ¬((f k).2.1.1 < 3 ∧ 0 < (f k).2.2 ∧ leave (f k) ≤ t) := by
    rintro ⟨v,q,y⟩
    have p := a.here.1
    have z : time (f k).1 < t := lt_of_lt_of_le (Nat.lt_add_of_pos_right q) y
    exact y.not_gt (a.here.2 z).2
  have p (j : ℕ) : scan 0 b j = min k j := by
    induction j with
    | zero => simp [scan]
    | succ j ih =>
      change b j (scan _ _ j) = _
      rw [ih]
      by_cases m : j < k
      · obtain ⟨⟨u,v⟩,r⟩ := a.before _ m
        rw [min_eq_right m.le,min_eq_right m]
        exact ite_eq_left ⟨u,v,r⟩
      rw [min_eq_left (not_lt.mp m),min_eq_left (by omega : k ≤ j+1)]
      exact ite_eq_right w
  exact (p 5).trans (min_eq_left a.bound)

theorem Trail.current (a : Trail f t k) : client f t = f k := by rw [client,a.slot]

end NR15.Solo
