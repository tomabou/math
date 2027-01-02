import NR15.Run.Roll

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

abbrev Tick (S X Y : Type) := Row (S × X) (S × Bool × Y)
abbrev Print (S X Y : Type) := Row ((ℕ × S) × Mem Y) (Mem X)

def pull (x : Bool) := if x then 1 else 0
def later (f : Mem X) (b : Bool) : Mem X := fun i => f (pull b + i)

/-- A batch before the simultaneous column loads. -/
inductive Tempo (q : Tick S X Y) : S → Mem X → S → ℕ → List Y → ℝ → Prop
  | nil (s : S) (buf : Mem X) : Tempo q s buf s 0 [] 0
  | cons {s u v : S} {buf : Mem X} {c : ℕ} {read : Bool} {y : Y}
      {l : List Y} {t b : ℝ} : q (s,buf 0) (u,read,y) t → 1 ≤ t →
      Tempo q u (later buf read) v c l b →
      Tempo q s buf v (pull read+c) (y::l) (t+b)

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

theorem Tempo.length (g : Tempo q s buf u i ds b) :
    i ≤ ds.length ∧ (ds.length:ℝ) ≤ b := by
  induction g with
  | nil => simp
  | @cons _ _ _ _ c r _ _ _ _ _ e _ ih =>
    have w : pull r ≤ 1 := by unfold pull;split <;> omega
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by omega,by linarith [ih.2]⟩

abbrev Counter (S X Y : Type) := (ℕ × Mem X) × S × ℕ × ℕ × Mem Y

def running (v : Counter S X Y) := decide (v.2.2.2.1 < v.1.1)
def consume (v : Counter S X Y) := (v.2.1,v.1.2 v.2.2.1)
def issued (a : Counter S X Y) (b : S × Bool × Y) : Counter S X Y :=
  (a.1,b.1,a.2.2.1+pull b.2.1,a.2.2.2.1+1,store a.2.2.2.2 a.2.2.2.1 b.2.2)

def advance (q : Tick S X Y) : Row (Counter S X Y) (Counter S X Y) :=
  fun x y t => running x = true ∧ 1 ≤ t ∧
    ∃ z, q (consume x) z t ∧ issued x z = y

theorem advance_bill (h : Bill F q) : Bill F (advance q) := by
  apply Bill.uniform
  intro I a v T z
  have bud : Budget T := fun i => (z i).2.1
  choose m t q₀ using fun i => (z i).2.2
  have o : Fixed F (consume (S:=S) (X:=X) (Y:=Y)) := by circuit
  have w : Fixed F (fun x : Counter S X Y × S × Bool × Y => issued x.1 x.2) := by circuit
  exact ((Paid.input.pair ((o.paid a bud).seq (h.paid t))).seq (w.paid _ bud)).congr q₀

theorem clock_bill (h : Bill F q) : Bill F (Stopped (advance q) running) :=
  (advance_bill h).stop (by circuit) fun e => ⟨e.1,e.2.1⟩

end Flow

end NR15.Run
