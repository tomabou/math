import NR15.Back.Instruction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}
variable {b₀ b₁ b₂ : State F X} {j₀ j₁ : Job F} {l₀ l₁ l₂ : List (Job F)}
  {book : List (Frame F)} {fr : Frame F} {hot₀ : Shape F} {w₀ : Word F X} {π : Queue F}
  {tariff : Rate (State F X)}

open Stack (put)

def initial (x : Entry F X) :=
  let s := x.1
  let r := x.2
  let l := Stack.empty (endJob F)
  if depth s = 0 then
    if op r = 9 then output s (put (order r) l) 0 (blank F)
    else if op r = 10 then
      let a := (Stack.front (frame s)).2
      output s (put (post (WP.push a)) l) 0 (WP.pop F)
    else if op r = 11 then output (resume s) l 0 (WP.pop F)
    else output s l 0 r
  else output (pause s (Front.advanceSkip (depth s) r)) l 0 (blank F)

theorem fixed_initial : Fixed F (initial (F:=F) (X:=X)) := by circuit

theorem begin_guard (x : Entry F X) :
    (initial x).1.1.1.1 = x.1.1 ∧ (initial x).1.2 = 0 := by
  unfold initial
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl⟩

def check (i : ℕ) (z : Word F X) := decide (tag z = i)

def tick (v : Sensor F X) (z : Word F X) :=
  if check 1 z then step v z
  else if check 2 z then ship z
  else if check 3 z then assign z
  else if check 4 z then branch z
  else postIt z

def price (v : Sensor F X) (z : Word F X) :=
  if check 1 z then toll v z
  else if check 2 z then (st z).1.tall
  else if check 3 z then 0
  else if check 4 z then charge z
  else 0

theorem fixed_check (i) : Fixed F (check (F:=F) (X:=X) i) := by circuit

end Back
end NR15.WP
