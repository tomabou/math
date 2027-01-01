import FastLDMI.Scan.Code.Result
import FastLDMI.Pulse.Left

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

/-! The extended driver calls the very same first-contact interpreter.
The list loops can also run over a smaller array of indices. -/

structure Tick (A : Type) where
  private mk ::
  val : A
  time : ℕ

namespace Tick
open Scan.Machine
variable {A B : Type} {f : A → B}

def pulse (p : Pulse A) : Tick A := ⟨p.val,1+p.time⟩

def link (p : Tick A) (g : A → Tick B) : Tick B :=
  let r := g p.val
  ⟨r.val,p.time+1+r.time⟩

instance : Bind Tick := ⟨link⟩

@[simp] theorem bind_val (p : Tick A) (g : A → Tick B) :
    (p >>= g).val = (g p.val).val := rfl

@[simp] theorem bind_time (p : Tick A) (g : A → Tick B) :
    (p >>= g).time = p.time+1+(g p.val).time := rfl

def flag (b : Bool) (p q : Unit → Tick A) : Tick A :=
  let r := if b then p () else q ()
  ⟨r.val,2+r.time⟩

theorem flag_val (b : Bool) (p q : Unit → Tick A) :
    (flag b p q).val = if b then (p ()).val else (q ()).val := by cases b <;> rfl

theorem flag_time (b : Bool) (p q : Unit → Tick A) :
    (flag b p q).time = 2+if b then (p ()).time else (q ()).time := by cases b <;> rfl

def peek (u : Option A) (p : Unit → Tick B) (q : A → Tick B) : Tick B :=
  match u with
  | none => let r := p (); ⟨r.val,3+r.time⟩
  | some x => let r := q x; ⟨r.val,3+r.time⟩

def plain (x : A) := pulse (Pulse.ref x)
def pair (x : A) (y : B) := pulse (Pulse.join x y)

def each (p : A → V → Tick A) (x : A) : List V → Tick A
  | [] => ⟨x,3⟩
  | i::is =>
    let y := p x i
    let z := each p y.val is
    ⟨z.val,7+y.time+z.time⟩

omit [Fintype V] [DecidableEq V] in
theorem each_val (p : A → V → Tick A) (x : A) (l : List V) :
    (each p x l).val = l.foldl (fun y i => (p y i).val) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [each,List.foldl_cons,ih]

omit [Fintype V] [DecidableEq V] in
theorem each_le {p : A → V → Tick A} (e : ∀ x i, (p x i).time ≤ n) (x : A) (l : List V) :
    (each p x l).time ≤ 3+l.length*(n+7) := by
  induction l generalizing x with
  | nil => simp [each]
  | cons i l ih =>
    simp only [each,List.length_cons,Nat.succ_mul]
    have := ih (p x i).val;have := e x i;omega

variable [DecidableEq K]

def run (p : Code d K n f) (x : A) : Tick B := ⟨f x,1+p.time x⟩

omit [Fintype V] in
@[simp] theorem run_val (p : Code d K n f) (x : A) : (run p x).val = f x := rfl

omit [Fintype V] in
theorem run_le (p : Code d K n f) (x : A) : (run p x).time ≤ 1+n :=
  Nat.add_le_add_left (p.bounded x) _

def takeList (x : List V) (p : Unit → Tick A) (q : V → List V → Tick A) : Tick A :=
  match x with
  | [] => let r := p (); ⟨r.val,3+r.time⟩
  | i::l => let r := q i l; ⟨r.val,5+r.time⟩

end Tick


end
end FastLDMI.Spoke
