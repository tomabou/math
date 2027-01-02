import NR15.WP.DriverPay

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

def Sent (chan : Channel F Z) (u : Z × Hub F) (x : Msg F)
    (v : Z × Hub F) (i : ℕ) :=
  if real x then chan u [x] v i else u = v ∧ i = 0

theorem Sent.blank (chan : Channel F Z) (w : Z × Hub F) :
    Sent chan w (WP.blank F) w 0 := ⟨rfl,rfl⟩

theorem Sent.send (h : real m₀ = true) (g : chan y₁ [m₀] y₂ j) :
    Sent chan y₁ m₀ y₂ j := by rw [Sent,ite_eq_left h];exact g

theorem Sent.lift (g : Sent chan y₁ m₀ y₂ j) (h : chan.Laws)
    (v : tick sens ((s₀,Stack.repr (endJob F) l₀),job) =
      output s₁ (Stack.repr (endJob F) l₁) i m₀) :
    Process sens bound chan s₀ (job :: l₀) y₁ s₁ l₁ y₂ (i+1+j) := by
  unfold Sent at g
  split at g
  next e => exact Runs.emit v e g
  next e =>
    obtain ⟨rfl,rfl⟩ := g
    have p := Robot.pulse (d:=robot sens) (s:=s₀) (u:=s₁) (stack:=l₀) (after:=l₁)
      (act₀:=job) (j:=i) (snd:=m₀) (R:=bound.ok) (e:=bound.cap)
      (B:=bound.batch) (L₀:=bound.fee) v
    exact h.silent p (Bool.eq_false_iff.mpr e)

theorem post_send (h : real m₀ = true) (g : chan y₁ [m₀] y₂ j) :
    Process sens bound chan s₀ (post m₀ :: l₀) y₁ s₀ l₀ y₂ (1+j) :=
  Runs.emit (i:=0) rfl h g

theorem register_step (h : chan.Laws) :
    Process sens bound chan s₀ (register x₁ :: l₀) y₁ (assign s₀ x₁) l₀ y₁
      (work s₀ x₁ / rate s₀ + 1) :=
  Runs.internal rfl h

theorem weld_step (g : chan y₁ [WP.weld F (keyAt s₀ i) (keyAt s₀ j)] y₂ k) :
    Process sens bound chan s₀ (connect F i j :: l₀) y₁ (merge s₀ i j) l₀ y₂ (1+k) :=
  Runs.emit (i:=0) rfl rfl g

theorem pivot_step (g : chan y₁ [WP.push (remember s₀ j)] y₂ k) :
    Process sens bound chan s₀ (repeatJob i j ref₀ m :: l₀) y₁ s₀
      (proc i (minId s₀ j) ref₀ m :: refund F :: l₀) y₂ (1+k) :=
  Runs.emit (i:=0) rfl rfl g

def jobs (s : State F X) (i j a b : ℕ) (l : List (Job F)) :=
  give s i :: give s j :: proc a b (target s a) (weight s a) ::
    connect F a b :: refund F :: refund F :: l

theorem test_step (h : chan.Laws) (a : minId s₀ i ≠ minId s₀ j)
    (g : Sent chan y₁ (warm s₀ (max (minId s₀ i) (minId s₀ j))) y₂ k) :
    Process sens bound chan s₀ (ask F i j :: l₀) y₁ s₀
      (jobs s₀ i j (max (minId s₀ i) (minId s₀ j)) (min (minId s₀ i) (minId s₀ j)) l₀)
      y₂ (1+k) := by
  refine g.lift (i:=0) h ?_
  change startPair _ _ _ (minId s₀ i) (minId s₀ j) _ = _
  rw [startPair,ite_eq_right a]
  rfl

theorem skip_step (h : chan.Laws) (a : minId s₀ i = minId s₀ j) :
    Process sens bound chan s₀ (ask F i j :: l₀) y₁ s₀ l₀ y₁ 1 := by
  refine Runs.internal (i:=0) ?_ h
  change startPair _ _ _ (minId s₀ i) (minId s₀ j) _ = _
  rw [startPair,ite_eq_left a]
  rfl

end Front
end NR15.WP
