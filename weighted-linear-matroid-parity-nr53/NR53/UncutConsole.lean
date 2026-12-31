import NR53.UncutThinRead
import NR53.UncutTwoLoops
import NR53.UncutSegments

/-! Contents of the running program. The proof track and all future scenes are omitted from this type. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

abbrev Options := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × Mem ℕ) × ℕ × ℕ
abbrev Console (F : Type) :=
  Options × ℕ × Cabinet F × Relay.Cache × Desk F × Relay.State × Pocket F

def options (a : Track F) : Options :=
  ((a.wide,a.capacity),(a.length,a.window),(logFactor a.wide,a.ranking),
    Alarm.rows (dial a.start),Alarm.cols (dial a.start))

def console (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) : Console F :=
  (a.options,i,thin (a.states i),heldAt a.start i,a.desk (a.pos i),a.row p i,a.stored p g i)

def ready (A : I → Track F) (p : Relay.Scan F) (g : Device F) (j : I → ℕ) :=
  fun i => (A i).console p g (j i)

theorem console_base (A : I → Track F) (p : Relay.Scan F) (g : Device F) (j : I → ℕ)
    (T : I → ℝ) :
    Paid F (ready A p g j) (ready A p g j) T := Paid.input

theorem update_cache (a : Track F) (i : ℕ) :
    (Relay.blockOf (stageAt a.start i)).1 = heldAt a.start (i+1) := by
  simp [heldAt]

theorem available {X Y : Type} (q : Code F X Y) {x : I → X}
    (h : ∀ i, ((q.run (x i)).2 : ℝ) ≤ T i) :
    Paid F x (fun i => (q.run (x i)).1) T :=
  ⟨q,1,fun i => ⟨rfl,by simpa using h i⟩⟩

/-! Preprocessing of a prepared instance. The ranking is part of Launch. Its construction from the sparse stacks is charged by the caller. -/
section

abbrev Launch (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Cabinet F × Grid F × Mem ℕ

def launch (a : Track F) : Launch F :=
  (((a.high,a.cols),a.wide,a.window),thin a.start,a.grid,a.ranking)

def opening (a : Track F) :=
  a.high + a.cols + setupTime (initial a.start).1.1 (initial a.start).1.2.1

theorem pay_order (h : Budget T) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).ranking) T :=
  (Fixed.var (F:=F) (X:=Launch F)).snd.snd.snd.paid _ h

structure Opening (a : Track F) (t : ℝ) : Prop where
  sound : a.Sound
  time : (a.opening:ℝ) ≤ t

namespace Opening
variable {t₄ : ℝ} (x₄ : Opening a₃ t₄)
include x₄

theorem sizes : (a₃.high:ℝ) ≤ t₄ ∧ (a₃.cols:ℝ) ≤ t₄ ∧
    (setupTime (initial a₃.start).1.1 (initial a₃.start).1.2.1:ℝ) ≤ t₄ := by
  have e := x₄.time
  unfold opening at e
  push_cast at e
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem length : ((a₃.wide+1:ℕ):ℝ) ≤ t₄ :=
  (Nat.cast_le.mpr x₄.sound.fit.cols).trans x₄.sizes.2.1

theorem one : 1 ≤ t₄ := (show (1:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) by simp).trans x₄.length

theorem width : (a₃.wide:ℝ) ≤ t₄ := (Nat.cast_le.mpr (Nat.le_succ _)).trans x₄.length

theorem depth : ((a₃.top+1:ℕ):ℝ) ≤ t₄ :=
  (Nat.cast_le.mpr (Nat.succ_le_succ x₄.sound.fit.sub)).trans x₄.length

end Opening

end

end Track
end Timeline
end Uncut

end NR53.Phys
