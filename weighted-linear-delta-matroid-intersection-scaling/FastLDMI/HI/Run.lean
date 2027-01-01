import FastLDMI.HI.Action

/-!
# The bounded search loop

The ending round is exclusive. Fuel counts both clock ticks and
forest mutations. No iteration is needed beyond the last unit of
fuel, since the invariant then forces the ending round.
-/
namespace FastLDMI.HI
open LDMI Finset Sum Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R]
    {z : Schedule T I R} {A : Mat (Axes T I) K} {S U : Session T I R K}
    {q : Option (Choice T I R)} {target fuel : ℕ} {w : Victory T I}

def Schedule.loop (z : Schedule T I R) (target : ℕ) : ℕ → Session T I R K → Move T I R K
  | 0, S => inl S
  | n+1, S =>
    if S.round = target then inl S else
      match z.step S with
      | inr w => inr w
      | inl U => z.loop target n U

def Schedule.run (z : Schedule T I R) (A : Mat (Axes T I) K) (target : ℕ) :=
  z.loop target (2*z.real.len + target) (z.begin A)

structure Ready (z : Schedule T I R) (A : Mat (Axes T I) K)
    (target fuel : ℕ) (S : Session T I R K) : Prop extends Good z A S where
  upper : S.round ≤ target
  paid : S.round = target → Paid S
  fuel_ok : 2 * Fintype.card I + target ≤ S.progress + fuel

def Concluded (z : Schedule T I R) (A : Mat (Axes T I) K) (target : ℕ) :
    Move T I R K → Prop
  | inl S => S.round = target ∧ Good z A S ∧ Paid S
  | inr w => w.distance < target ∧ w.Valid A

omit [DecidableEq K] in
theorem Action.progress (a : Action z A S q (inl U)) (h : Good z A S) :
    Good z A U ∧ U.progress = S.progress + 1 ∧ S.round ≤ U.round ∧
      U.round ≤ S.round + 1 ∧ (S.round < U.round → Paid U) := by
  cases a with
  | clock done =>
    refine ⟨h.clock done,?_,Nat.le_succ _,le_rfl,fun _ => S.paid_clock⟩
    simp [Session.progress,Session.clock,tick]; omega
  | publish step act win alloc =>
    refine ⟨h.publish step act win.2 alloc,?_,le_rfl,Nat.le_succ _,fun b => (lt_irrefl _ b).elim⟩
    simp [Session.progress,Session.publish,add,Nat.add_assoc]

omit [DecidableEq K] in
theorem Ready.next (r : Ready z A target (fuel+1) S) (lt : S.round < target)
    (a : Action z A S q (inl U)) : Ready z A target fuel U := by
  obtain ⟨u,inc,_,tick,paid⟩ := a.progress r.toGood
  have := r.fuel_ok
  exact ⟨u,by omega,fun e => paid (by omega),by omega⟩

omit [DecidableEq K] in
theorem Action.valid (a : Action z A S q (inr w)) : w.distance = S.round ∧ w.Valid A := by
  cases a with
  | found d ok => exact ⟨d,ok⟩

theorem Ready.loop (room : 2 * Fintype.card I < Fintype.card R)
    (r : Ready z A target fuel S) : Concluded z A target (z.loop target fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have := r.length
    have low := r.fuel_ok
    have high := r.upper
    unfold Session.progress at low
    have eq : S.round = target := by omega
    exact ⟨eq,r.toGood,r.paid eq⟩
  | succ n ih =>
    rw [Schedule.loop]
    split
    · rename_i eq
      exact ⟨eq,r.toGood,r.paid eq⟩
    rename_i ne
    have lt := lt_of_le_of_ne r.upper ne
    have act := r.toGood.action room
    cases e : z.step S with
    | inl U =>
      rw [e] at act
      exact ih (r.next lt act)
    | inr w =>
      rw [e] at act
      exact ⟨act.valid.1.trans_lt lt,act.valid.2⟩

omit [DecidableEq K] in
theorem Schedule.ready (z : Schedule T I R) (alt : Alt A) (target : ℕ) :
    Ready z A target (2*z.real.len+target) (z.begin A) :=
  ⟨z.good alt,Nat.zero_le _,fun _ => by simp [Paid,Schedule.begin],
    by simp [Session.progress,Schedule.begin,Axis.length_eq]⟩

theorem Schedule.concluded (z : Schedule T I R) (room : 2 * Fintype.card I < Fintype.card R)
    (alt : Alt A) (target : ℕ) : Concluded z A target (z.run A target) :=
  (z.ready alt target).loop room

end FastLDMI.HI
