import NR15.Back.Enter
import NR15.Back.Price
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

def robot (v : Sensor F X) : UnitCode F (State F X) (Job F) where
  eof := endJob F
  knows := by circuit
  idle := blank F
  sends := fixed_blank
  enter := initial
  use := fun _ => 0
  init := Quick.fixed _ fixed_initial
  tick := tick v
  price := price v
  pay := Quick.choice (fixed_check 1) (quick_step v)
    (Quick.choice (fixed_check 2) quick_ship
      (Quick.choice (fixed_check 3) (Quick.fixed (fun _ => 0) fixed_assign)
        (Quick.choice (fixed_check 4) quick_branch
          (Quick.fixed (fun _ => 0) (show Fixed F (postIt (F:=F) (X:=X)) by circuit)))))

def pace (v : Sensor F X) (c : Settings F X) :=
  max (c.amt * (c.tall + v.width c.board + 1)) c.speed

def maxWait (c : Settings F X) :=
  max ((maxRow c.tile+1)/c.amt) (maxRow c.total/c.speed)

def rate (c : Settings F X) (B : ℕ) : Rate (State F X) :=
  ⟨fun a => a.1 = c,maxWait c,B,(c.tall:ℝ)+1⟩

theorem by_width (j : ℕ) (v : 0 < k) : j ≤ (j/k+1)*k := by
  have a := Nat.mod_add_div j k
  have b := Nat.mod_lt j v
  rw [Nat.succ_mul,mul_comm (j/k)];omega

theorem guard (v : Sensor F X) (z : Word F X) (a : 0 < (st z).1.amt)
    (b : 0 < (st z).1.speed) :
    (tick v z).1.1.1.1 = (st z).1 ∧ (tick v z).1.2 ≤ maxWait (st z).1 ∧
      price v z ≤ (st z).1.tall + ((tick v z).1.2+1) * pace v (st z).1 := by
  unfold tick price
  split
  · obtain ⟨y,t,u⟩ := step_guard v z
    rw [t,y]
    refine ⟨rfl,le_max_of_le_left (Nat.div_le_div_right u),le_add_left ?_⟩
    apply le_trans (Nat.mul_le_mul_right _ (by_width (Scan.charge v (scanData z)) a))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  split
  · unfold ship send;split <;> exact ⟨rfl,Nat.zero_le _,Nat.le_add_right ..⟩
  split
  · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  split
  · obtain ⟨y,t,u⟩ := branch_guard z
    rw [t]
    exact ⟨y,le_max_of_le_right (Nat.div_le_div_right u),
      le_add_left ((by_width _ b).trans (Nat.mul_le_mul_left _ (le_max_right ..)))⟩
  exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

variable {K ρ : ℝ}

theorem valid (v : Sensor F X) (a : 0 < cfg₀.amt) (b : 0 < cfg₀.speed)
    (t : (pace v cfg₀ : ℝ) ≤ ρ) :
    (robot v).Valid (fun s => s.1 = cfg₀) (maxWait cfg₀) ((cfg₀.tall:ℝ)+1) ρ := by
  constructor
  · intro x o
    change (initial x).1.1.1.1 = _ ∧ (initial x).1.2 ≤ _ ∧
      ((0:ℕ):ℝ)+1 ≤ _ + ((initial x).1.2:ℝ)*ρ
    rw [(begin_guard x).1,(begin_guard x).2]
    exact ⟨o,Nat.zero_le _,by simp⟩
  intro x o
  have e : (st x).1 = cfg₀ := o
  obtain ⟨y,l,r⟩ := guard v x (e ▸ a) (e ▸ b)
  rw [e] at y l r
  refine ⟨y,l,?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr r
  push_cast at h
  change (price v x:ℝ)+1 ≤ _ + ((tick v x).1.2+1:ℝ)*ρ
  linarith only [h,mul_le_mul_of_nonneg_left t
    (show (0:ℝ) ≤ ((tick v x).1.2:ℝ)+1 by positivity)]

theorem sound (v : Sensor F X) (a : 0 < cfg₀.amt) (b : 0 < cfg₀.speed)
    (t : (pace v cfg₀ : ℝ) ≤ ρ) (q : 0 < n) (u : 0 < B)
    (k : (maxWait cfg₀:ℝ)*ρ + B*((cfg₀.tall:ℝ)+1)+B ≤ K) :
    (robot v).gear.Sound (Robot.setting (fun s => s.1 = cfg₀) (maxWait cfg₀) B
      ((cfg₀.tall:ℝ)+1)) real (blank F) (blank F) n B K ρ :=
  (valid v a b t).sound q u ((Nat.cast_nonneg _).trans t) rfl
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) k

end Back
end NR15.WP
