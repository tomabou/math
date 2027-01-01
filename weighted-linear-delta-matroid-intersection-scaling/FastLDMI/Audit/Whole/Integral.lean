import FastLDMI.Audit.Whole.Connect
import FastLDMI.ReductionSigned
import FastLDMI.Audit.DigitSteps.Unique

/-! # Use the delivered integral slots as the signed solver's input -/

namespace FastLDMI.Whole
open Scaling.DigitSteps
set_option maxHeartbeats 230000

variable {A B C D E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}


open Reduction
/-- A denominator-one slot and its signed view are the same cell. Its
payload is the numerator. This function only changes the addressing view.
The proof below pins down all entries on the valid domain. -/
def payload (a : Signed.Slots A m) : Scaling.Arg A m :=
  (a.1,a.2.1.num,fun i => (a.2.2 i).num)

theorem payload_rational (x : Scaling.Arg A m) : payload (Signed.rational x) = x := by
  simp [payload,Signed.rational]

theorem payload_valid {a : Signed.Slots A m} {x : Scaling.Arg A m}
    (h : a = Signed.rational x) : payload a = x :=
  (congrArg payload h).trans (payload_rational x)

def feed (r : Route P (Scaling.Arg A m) B) : Route P (Signed.Slots A m) B :=
  fun a => r (payload a)

theorem feed_single {r : Route P (Scaling.Arg A m) B} (h : Single r) :
    Single (feed r) :=
  fun e f => h e f

/-- Prefix one closed local program followed by a transfer. The initial
one is used from the computed pair, including the retained reference. -/
def withOne (r : Route P (ℚ × A) B) : Route P A B :=
  fun x y l =>
    let a := eval (Signed.one A) x
    ∃ j, r ((a.value.1 : ℚ),a.value.2) y j ∧
      l = inner (embed P a.log ++ [.unit .pass]) ++ j

theorem one_time (P : Scaling.Routines X S m) (x : A) :
    ticks (inner (embed P (eval (Signed.one A) x).log ++ [.unit .pass])) = 5 := by
  rw [inner_time,ticks_append,ticks_embed]
  rfl

theorem one_single {r : Route P (ℚ × A) B} (h : Single r) :
    Single (withOne r) := by
  rintro _ _ _ _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  obtain ⟨rfl,rfl⟩ := h a b
  exact ⟨rfl,rfl⟩

theorem one_iff (r : Route P (ℚ × A) B) (x : A) (y : B) (t : ℕ) :
    observe (withOne r) x y t ↔ ∃ s, observe r (1,x) y s ∧ t = s + 5 := by
  have i : ((eval (Signed.one A) x).value.1 : ℚ) = 1 := by
    rw [(eval_spec _ _).1]
    exact Int.cast_one
  simp only [observe,withOne,i]
  constructor
  · rintro ⟨_,⟨j,h,rfl⟩,rfl⟩
    exact ⟨_,⟨j,h,rfl⟩,by rw [append,one_time,Nat.add_comm]⟩
  · rintro ⟨_,⟨j,h,rfl⟩,rfl⟩
    exact ⟨_,⟨j,h,rfl⟩,by rw [append,one_time,Nat.add_comm]⟩

/-- Lift a script by preserving every local event and every verified
call receipt without introducing another transfer charge. -/
def script {t : Scaling.Task A B} (s : Scaling.Script P t) : Route P A B :=
  fun x y l => ∃ j, execute s x y j ∧ l = inner j

theorem script_single {t : Scaling.Task A B} (s : Scaling.Script P t)
    (h : P.Deterministic) : Single (script s) := by
  rintro _ _ _ _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  obtain ⟨rfl,rfl⟩ := Scaling.DigitSteps.single s h a b
  exact ⟨rfl,rfl⟩

theorem script_exact {t : Scaling.Task A B} (s : Scaling.Script P t)
    (x : A) (y : B) (n : ℕ) : observe (script s) x y n ↔ t x y n := by
  rw [script_iff s]
  constructor
  · rintro ⟨_,⟨j,a,rfl⟩,u⟩
    exact ⟨j,a,(inner_time _).symm.trans u⟩
  · rintro ⟨j,a,rfl⟩
    exact ⟨_,⟨j,a,rfl⟩,inner_time _⟩

end FastLDMI.Whole
