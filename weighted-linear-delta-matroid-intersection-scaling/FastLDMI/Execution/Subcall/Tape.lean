import FastLDMI.ServiceTime

/-! # Service routines with no clock input or task instruction -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- Every recorded entry is a primitive instruction or a concrete
expression in the time monad. There is no field for entering a cost. -/
inductive Item where
  | unit : Steps.Event → Item
  | expr {A : Type} : Pulse A → Item

abbrev Tape := List Item

def Item.ticks : Item → ℕ
  | .unit _ => 1
  | .expr p => p.time

def elapsed (l : Tape) : ℕ := (l.map Item.ticks).sum

def units (l : List Steps.Event) : Tape := l.map Item.unit

def eval (q : Pulse A) : Tape := [.expr q]

def number (z : Steps.Evaluation A) : Tape := units z.events

theorem append (l r : Tape) : elapsed (l ++ r) = elapsed l + elapsed r := by
  simp [elapsed]

theorem count_units (l : List Steps.Event) : elapsed (units l) = l.length := by
  induction l with
  | nil => rfl
  | cons e t h =>
    change 1 + elapsed (units t) = t.length + 1
    rw [h,Nat.add_comm]

theorem count_eval (p : Pulse A) : elapsed (eval p) = p.time := Nat.add_zero _

theorem count_num {f : A → B} (p : Machine.Prog f) (x : A) :
    elapsed (number (Steps.runProg p x)) = (Dispatch.eval p x).ticks :=
  (count_units _).trans (Steps.prog_exact p x).2

theorem value_num {f : A → B} (p : Machine.Prog f) (x : A) :
    (Steps.runProg p x).value = (Dispatch.eval p x).out :=
  (Steps.prog_exact p x).1

abbrev Routine (A B : Type) := A → B → Tape → Prop

def Exact (op : Scaling.Task A B) (run : Routine A B) : Prop :=
  ∀ x y t, op x y t ↔ ∃ l, run x y l ∧ t = elapsed l

def Unique (run : Routine A B) : Prop :=
  ∀ ⦃x y z l k⦄, run x y l → run x z k → y = z ∧ l = k

def direct (p : A → Pulse B) : Routine A B :=
  fun x y l => y = (p x).val ∧ l = eval (p x)

def load (p : Pulse U) (r : Routine A B) : Routine A B :=
  fun x y l => ∃ k, r x y k ∧ l = eval p ++ units [.store] ++ k

theorem direct_exact (p : A → Pulse B) : Exact (Platter.procedure p) (direct p) := by
  intro x y t
  simp [Platter.procedure,direct,count_eval]

theorem direct_unique (p : A → Pulse B) : Unique (direct p) :=
  fun ⦃_ _ _ _ _⦄ a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

theorem load_exact (p : Pulse U) {f : U → Task A B} {r : Routine A B}
    (e : Exact (f p.val) r) : Exact (Global.Spiral.start p f) (load p r) := by
  intro x y t
  constructor
  · rintro ⟨k,d,rfl⟩
    obtain ⟨l,u,rfl⟩ := (e _ _ _).mp d
    exact ⟨_,⟨l,u,rfl⟩,by rw [append,append,count_eval,count_units];rfl⟩
  · rintro ⟨_,⟨l,u,rfl⟩,rfl⟩
    exact ⟨elapsed l,(e _ _ _).mpr ⟨l,u,rfl⟩,by rw [append,append,count_eval,count_units];rfl⟩

theorem load_unique (p : Pulse U) {r : Routine A B} (h : Unique r) :
    Unique (load p r) := by
  rintro x y z l k ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  obtain ⟨rfl,rfl⟩ := h a b
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Subcalls
