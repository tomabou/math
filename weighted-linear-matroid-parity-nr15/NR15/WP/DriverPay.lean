import NR15.WP.Driver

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

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

theorem valid (v : Sensor F X) (d : 0 < mode.1.1.2)
    (t : ((mode.1.1.2 * pace v mode : ℕ):ℝ) ≤ ρ) :
    (robot v).Valid (active F mode) (maxWait mode) ((mode.1.1.1:ℝ)+1) ρ := by
  have r : 0 ≤ ρ := (Nat.cast_nonneg _).trans t
  constructor
  · intro x o
    change (initial x).1.1.1.1 = mode ∧ (initial x).1.2 ≤ _ ∧
      ((0:ℕ):ℝ)+1 ≤ _ + ((initial x).1.2:ℝ)*ρ
    unfold initial
    split <;> exact ⟨o,Nat.zero_le _,by dsimp [output];simp⟩
  intro x o
  have e : (st x).1 = mode := o
  obtain ⟨a,b,g⟩ := (light_charge v x).resolve_right (by
    rw [rate,e];exact d.ne')
  rw [e] at b
  refine ⟨a.trans e,b,?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr g
  unfold depth rate at h
  rw [e] at h
  push_cast at h t
  change (cost v x:ℝ)+1 ≤ _ + ((tick v x).1.2+1:ℝ)*ρ
  rw [mul_assoc] at h
  linarith only [h,mul_le_mul_of_nonneg_left t
    (show (0:ℝ) ≤ ((tick v x).1.2:ℝ)+1 by positivity)]

theorem sound (v : Sensor F X) (d : 0 < mode.1.1.2)
    (t : ((mode.1.1.2 * pace v mode : ℕ):ℝ) ≤ ρ) (q : 0 < n) (u : 0 < B)
    (k : ((maxWait mode:ℝ)*ρ+B*((mode.1.1.1:ℝ)+1)+B) ≤ K) :
    (robot v).gear.Sound (Robot.setting (active F mode) (maxWait mode) B
      ((mode.1.1.1:ℝ)+1)) real (blank F) (blank F) n B K ρ :=
  (valid v d t).sound q u ((Nat.cast_nonneg _).trans t) rfl
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) k

theorem relay_idle (v : Sensor F X) (h : Relay chan conf z) :
    Relay (Stage (robot v) bound chan) conf ((robot v).loc s₀ [],z) := by
  apply idle_relay h
  intro m g
  have a : op m ≠ 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  change initial (s₀,m) = _
  rw [initial,ite_eq_right a];rfl

def Process (v : Sensor F X) (t : Rate (State F X)) (chan : Channel F Z) :=
  Runs (robot v) t chan

theorem received (h : chan.Laws)
    (g : Process sens bound chan s₀
      [register x₁,register x₂,ask F (ticket x₁) (ticket x₂)] y₁ s₁ l₁ y₂ i) :
    runLayer (robot sens) bound chan (states (robot sens) s₀ [] y₁) [probe (x₁,x₂)]
      (states (robot sens) s₁ l₁ y₂) i := by
  simpa using (Runs.receive (x₀:=probe (x₁,x₂)) (i:=0) (u₁:=s₀) rfl g h)

end Front
end NR15.WP
