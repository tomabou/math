import NR53.UncutObservations
import NR53.UncutLedger

/-! Exact agreement between the request and resume programs and the two segments of the proved trace, for the pocket actually obtained in the ranked scan. -/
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

def frontArg (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) : ToClock F :=
  (i,control (a.states i) (a.frame i) (a.stored p g i))

def backArg (a : Track F) (p : Relay.Scan F) (g : Device F) (i : ℕ) : FromClock F :=
  ((i,backInput (a.states i) (a.frame i) (a.stored p g i) (heads a.wide (a.states i))),
    owners (hopBack (a.states i)))

def issuance (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (i : ℕ) :=
  (J.request.run (a.frontArg p g i)).2 + (J.resume.run (a.backArg p g i)).2

def joined (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (i : ℕ) :=
  stitch (J.request.run (a.frontArg p g i)).1 a.length (J.resume.run (a.backArg p g i)).1

theorem issue_eq (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : Device F) :
    (∀ j < 2*a₃.length, a₃.tape (a₃.pos i₀+j) = a₃.joined J p₁ g i₀ j) ∧
    a₃.issuance J p₁ g i₀ ≤
      J.C*((8+bulks (a₃.joined J p₁ g i₀) (2*a₃.length))*(a₃.wide+2)) := by
  have r := reconstructed (g₃:=g) u e h.le
  have y := u.commands i₀ h _ r (a₃.frame i₀)
  simp only [Nat.zero_add] at y
  have m : (a₃.states i₀).1.1.1.1.1.2 = a₃.top := congrArg Prod.snd (dims _ _)
  have k := leading_eq (v₀:=a₃.frame i₀) r
  rw [m] at k
  have z : a₃.joined J p₁ g i₀ = J.commands i₀ (a₃.states i₀) (a₃.frame i₀)
      (a₃.stored p₁ g i₀) (heads a₃.wide (a₃.states i₀)) := by
    unfold joined length
    rw [← k]
    rfl
  rw [z]
  exact y

theorem front_segment (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : Device F) : ∀ j < a₃.length, a₃.tape (a₃.pos i₀+j) =
      (J.request.run (a₃.frontArg p₁ g i₀)).1 j := by
  intro j l
  rw [(issue_eq u e h g).1 _ (by omega),joined,stitch,ite_eq_left l]

theorem back_segment (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (h : i₀ < a₃.stops)
    (g : Device F) : ∀ j < a₃.length, a₃.tape (a₃.middle i₀+j) =
      (J.resume.run (a₃.backArg p₁ g i₀)).1 j := by
  intro j l
  rw [show a₃.middle i₀ = a₃.pos i₀ + a₃.length by rfl,Nat.add_assoc,
    (issue_eq u e h g).1 _ (by omega),joined,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]

/-! The generation charge is paid for exactly the calls made by the direct scanner and the two issuer programs. Each tag is counted at its own offset. -/
def issueFee (J : Issuer F) (n m k : ℕ) := J.C*((8*k + 20*(m+1))*(n+2))

theorem accrued (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (g : Device F) :
    ∑ i ∈ Finset.range a₃.stops, bulks (a₃.joined J p₁ g i) (2*a₃.length) ≤ 20*(a₃.top+1) := by
  let q := fun i => if Held.Online.tag (a₃.tape i) = 0 then 1 else 0
  have h := sum_parts q (2*a₃.length) a₃.stops
  refine le_trans (b:=∑ i ∈ Finset.range a₃.stops, partSum q (i*(2*a₃.length)) (2*a₃.length)) ?_
    (h.le.trans ?_)
  · exact le_of_eq (sum_congr rfl fun i x =>
      bulk_slice _ _ _ _ (issue_eq u e (mem_range.mp x) g).1)
  have b := bulk_slice a₃.tape a₃.tape 0 (a₃.pos a₃.stops) (by intro i _;rw [zero_add])
  simp only [partSum,zero_add] at b
  exact b.symm.trans_le u.mass

theorem generation (u : Recorded J a₃) (e : Relay.Performs p₁ c₀) (g : Device F) :
    ∑ i ∈ Finset.range a₃.stops, a₃.issuance J p₁ g i ≤
      issueFee J a₃.wide a₃.top a₃.stops := by
  apply (sum_le_sum fun i x => (issue_eq u e (mem_range.mp x) g).2).trans
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    Nat.mul_comm a₃.stops 8]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (accrued u e g)))

end Track
end Timeline
end Uncut

end NR53.Phys
