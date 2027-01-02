import NR15.WP.Choose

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

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

def check (k : ℕ) (x : Word F X) := decide (code x.2 = k)
def tick (v : Sensor F X) (x : Word F X) :=
  if check 1 x then openPair x
  else if check 2 x then closePair x
  else if check 3 x then resolve v x
  else if check 4 x then openChild x
  else if check 5 x then preload x
  else passive x

def cost (v : Sensor F X) (x : Word F X) :=
  if check 1 x then depth (st x)
  else if check 2 x then depth (st x)
  else if check 3 x then charge v x
  else if check 4 x then depth (st x)
  else if check 5 x then fee x
  else 0

theorem fixed_check (j) : Fixed F (check (F:=F) (X:=X) j) := by circuit

def robot (v : Sensor F X) : UnitCode F (State F X) (Job F) where
  eof := endJob F
  knows := by circuit
  idle := blank F
  sends := fixed_blank
  enter := initial
  use := fun _ => 0
  init := Quick.fixed _ fixed_initial
  tick := tick v
  price := cost v
  pay := Quick.choice (fixed_check 1) quick_openPair
    (Quick.choice (fixed_check 2) quick_closePair
      (Quick.choice (fixed_check 3) (quick_resolve v)
        (Quick.choice (fixed_check 4) quick_openChild
          (Quick.choice (fixed_check 5) quick_preload
            (Quick.fixed (fun _ => 0) (show Fixed F (passive (F:=F) (X:=X)) by circuit))))))

def pace (v : Sensor F X) (c : Mode X) := c.1.1.1 + v.width c.2.2 + 1
def maxWork (c : Mode X) := 3*widest c+3
def maxWait (c : Mode X) := maxWork c / c.1.1.2
def active (F : Type) (c : Mode X) (s : State F X) := s.1 = c
def price (c : Mode X) (B : ℕ) : Rate (State F X) :=
  ⟨active F c,maxWait c,B,(c.1.1.1:ℝ)+1⟩

theorem light_charge (v : Sensor F X) (x : Word F X) :
    (tick v x).1.1.1.1 = (st x).1 ∧ (tick v x).1.2 ≤ maxWait (st x).1 ∧
    cost v x ≤ depth (st x) + (((tick v x).1.2+1)*rate (st x)) * pace v (st x).1
    ∨ rate (st x) = 0 := by
  by_cases l : rate (st x) = 0
  · exact Or.inr l
  left
  have account (f d : ℕ) (b : d ≤ maxWork (st x).1)
      (h : f ≤ d * pace v (st x).1) :
      d/rate (st x) ≤ maxWait (st x).1 ∧
      f ≤ depth (st x) + ((d/rate (st x)+1)*rate (st x)) * pace v (st x).1 := by
    have a := Nat.mod_add_div d (rate (st x))
    have t := Nat.mod_lt d (Nat.pos_of_ne_zero l)
    refine ⟨Nat.div_le_div_right b,h.trans (le_add_left (Nat.mul_le_mul_right _ ?_))⟩
    rw [Nat.succ_mul,mul_comm (d/rate (st x))]
    omega
  unfold cost tick
  split
  · unfold openPair startPair
    dsimp only
    split <;> exact ⟨rfl,Nat.zero_le _,Nat.le_add_right ..⟩
  split
  · exact ⟨rfl,Nat.zero_le _,Nat.le_add_right ..⟩
  split
  · let z := input x
    obtain ⟨f,g⟩ := due_limit v z (min_le_right ..)
    have h := panel_width (st x) (tone (st x) (larger x.2))
    have d : z.1.1.1.1.1 ≤ widest (st x).1 := h
    exact ⟨rfl,account _ _ (g.trans (by unfold maxWork;omega)) (Nat.mul_le_mul_right _ f)⟩
  split
  · exact ⟨rfl,Nat.zero_le _,Nat.le_add_right ..⟩
  split
  · have a : (assign (st x) (obj x)).1 = (st x).1 := by unfold assign;split <;> rfl
    have b : fee x ≤ maxWork (st x).1 := by
      have t := panel_width (st x) (kind (obj x))
      unfold fee work maxWork;split <;> omega
    exact ⟨a,account _ _ b (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩
  exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

end Front
end NR15.WP
