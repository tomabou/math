import NR53.UncutTwoLoops
import NR53.UncutAlarmStep
import NR53.UncutSegments

/-! A local envelope for a complete stop. All prices in it come from actual runs or scalar loop lengths. -/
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

def charge (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (δ : ℝ) (i : ℕ) : ℝ :=
  ((a.wide+1:ℕ):ℝ) + a.frontCost δ i + a.backCost δ i + a.alarmCost p i +
    a.issuance J p g i + a.advanceCost p g i

structure Fund (J : Issuer F) (a : Track F) (p : Relay.Scan F) (g : Device F)
    (δ : ℝ) (i : ℕ) (T : ℝ) : Prop where
  enough : ((a.wide+1:ℕ):ℝ) ≤ T
  before : a.frontCost δ i ≤ T
  after : a.backCost δ i ≤ T
  clock : a.alarmCost p i ≤ T
  sending : (a.issuance J p g i:ℝ) ≤ T
  reading : (a.advanceCost p g i:ℝ) ≤ T

theorem funded (u : i₀ < a₃.stops) :
    Fund J a₃ p₁ g₃ δ i₀ (a₃.charge J p₁ g₃ δ i₀) := by
  have b := front_one (δ:=δ) u
  have c := back_one (δ:=δ) u
  have e := alarm_one (p₁:=p₁) u
  have f : (0:ℝ) ≤ a₃.issuance J p₁ g₃ i₀ := by positivity
  have r : (0:ℝ) ≤ a₃.advanceCost p₁ g₃ i₀ := by positivity
  have z : (0:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) := by positivity
  unfold charge
  constructor <;> linarith only [b,c,e,f,r,z]

theorem Fund.len {t : ℝ} (h : Fund J a₃ p₁ g₃ δ i₀ t) : (a₃.wide:ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.le_succ _)).trans h.enough

theorem Fund.one {t : ℝ} (h : Fund J a₃ p₁ g₃ δ i₀ t) : 1 ≤ t :=
  (show (1:ℝ) ≤ ((a₃.wide+1:ℕ):ℝ) by simp).trans h.enough

theorem Sound.length_at (x : a₃.Sound) (i : ℕ) : (a₃.states i).1.1.1.1.1.1 = a₃.wide :=
  (congrArg Prod.fst (dims _ i)).trans x.axes

theorem Sound.top_at (_x : a₃.Sound) (i : ℕ) : (a₃.states i).1.1.1.1.1.2 = a₃.top :=
  congrArg Prod.snd (dims _ i)

end Track

end Timeline

end Uncut

end NR53.Phys
