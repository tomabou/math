import WLMI.History.Policy

/-!
# Observing an interruptible computation

An instruction is recorded on its last paid tick. Alarm bookkeeping
stretches each underlying tick by a factor of three. Nested alarms
therefore keep precisely the events that were allowed to finish.
-/
noncomputable section
namespace WLMI.History
open Model Twin

abbrev Event := Instruction × V

inductive Journal (X : Type) where
  | done : X → Journal X
  | tick : Option Event → (Unit → Journal X) → Journal X

namespace Journal
variable {X Y Z U : Type} {n : ℕ}

def erase : Journal X → Log X
  | done x => .done x
  | tick _ f => .step fun _ => erase (f ())

def events : Journal X → List Event
  | done _ => []
  | tick none f => events (f ())
  | tick (some e) f => e :: events (f ())

theorem length_le (j : Journal X) : j.events.length ≤ j.erase.eval.2 := by
  induction j with
  | done => exact le_rfl
  | tick e f ih =>
    have h := ih ()
    cases e <;> simp only [events, List.length_cons, erase, Log.eval, addCost] <;> omega

def pay : ℕ → (Unit → Journal X) → Journal X
  | 0, f => f ()
  | n+1, f => tick none (fun _ => pay n f)

def bind : Journal X → (X → Journal Y) → Journal Y
  | done x, g => g x
  | tick e f, g => tick e (fun _ => bind (f ()) g)

def watch : ℕ → Journal X → Journal (Option X)
  | _, done x => pay 3 fun _ => done (some x)
  | 0, tick _ _ => pay 3 fun _ => done none
  | n+1, tick e f => pay 2 fun _ => tick e (fun _ => watch n (f ()))

@[simp] theorem erase_pay (n : ℕ) (f : Unit → Journal X) :
    (pay n f).erase = Log.pay n (fun _ => (f ()).erase) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pay, erase, ih, Log.pay]

@[simp] theorem erase_bind (j : Journal X) (f : X → Journal Y) :
    (bind j f).erase = Log.bind j.erase (fun x => (f x).erase) := by
  induction j with
  | done => rfl
  | tick e f ih => simp only [bind, erase, ih, Log.bind]

@[simp] theorem erase_watch (n : ℕ) (j : Journal X) :
    (watch n j).erase = Log.watch n j.erase := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | done => rfl
    | tick e f => simp only [watch, erase_pay, erase, ih, Log.watch]; rfl

def fill : (n : ℕ) → (Fin n → Journal Y) → Journal (Fin n → Y)
  | 0, _ => pay 1 fun _ => done Fin.elim0
  | n+1, f => pay 3 fun _ =>
    bind (f 0) fun y =>
    bind (fill n (fun i => f i.succ)) fun a => done (Fin.cons y a)

def stream (f : Y → Journal (Z × Y)) : (n : ℕ) → Y → Journal (Fin n → Z)
  | 0, _ => pay 1 fun _ => done Fin.elim0
  | n+1, y => pay 3 fun _ =>
    bind (f y) fun v =>
    bind (stream f n v.2) fun a => done (Fin.cons v.1 a)

def countdown (f : Fin n → Y → Journal Y) : (m : ℕ) → m ≤ n → Y → Journal Y
  | 0, _, y => done y
  | m+1, h, y => pay 3 fun _ =>
    bind (f ⟨m,h⟩ y) (countdown f m (Nat.le_of_succ_le h))

def fold (f : Fin n → Y → Journal Y) (z : Journal Y) : Journal Y :=
  bind z (countdown f n le_rfl)

def unwind (f : U → List U → Y → Journal Y) : List U → Y → Journal Y
  | [], y => pay 1 fun _ => done y
  | u :: us, y => pay 3 fun _ =>
    bind (f u us y) fun z => unwind f us z

def repeatLog (f : Y → Journal (Y ⊕ Z)) : ℕ → Y → Journal (Option Z)
  | 0, _ => pay 1 fun _ => done none
  | n+1, y => pay 3 fun _ => bind (f y) fun v =>
    match v with
    | .inl z => repeatLog f n z
    | .inr z => pay 1 fun _ => done (some z)

@[simp] theorem erase_fill (f : Fin n → Journal Y) :
    (fill n f).erase = Log.fill n (fun i => (f i).erase) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fill, erase_pay, erase_bind, ih, Log.fill, erase]

@[simp] theorem erase_stream (f : Y → Journal (Z × Y)) (n : ℕ) (x : Y) :
    (stream f n x).erase = Log.stream (fun y => (f y).erase) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [stream, erase_pay, erase_bind, ih, Log.stream, erase]

@[simp] theorem erase_countdown (f : Fin n → Y → Journal Y) (m : ℕ) (h : m ≤ n) (x : Y) :
    (countdown f m h x).erase = Log.countdown (fun i y => (f i y).erase) m h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [countdown, erase_pay, erase_bind, ih, Log.countdown]

@[simp] theorem erase_fold (f : Fin n → Y → Journal Y) (j : Journal Y) :
    (fold f j).erase = Log.fold (fun i y => (f i y).erase) j.erase := by
  simp only [fold, Log.fold, erase_bind, erase_countdown]

@[simp] theorem erase_unwind (f : U → List U → Y → Journal Y) (l : List U) (x : Y) :
    (unwind f l x).erase = Log.unwind (fun v vs y => (f v vs y).erase) l x := by
  induction l generalizing x with
  | nil => rfl
  | cons u us ih => simp only [unwind, erase_pay, erase_bind, ih, Log.unwind]

@[simp] theorem erase_repeat (f : Y → Journal (Y ⊕ Z)) (n : ℕ) (x : Y) :
    (repeatLog f n x).erase = Log.repeatLog (fun y => (f y).erase) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [repeatLog, erase_pay, erase_bind, Log.repeatLog]
    congr 1
    funext u
    congr 1
    funext v
    cases v with
    | inl => exact ih _
    | inr => rfl

end Journal
end WLMI.History
