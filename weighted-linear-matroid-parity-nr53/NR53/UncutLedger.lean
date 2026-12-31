import NR53.UncutComplete
import NR53.UncutInvoice

/-! Sum the actual costs over consecutive pieces of a tape, with no appeal to any worst-case bound for an individual piece. -/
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

def partSum {Y : Type} [AddCommMonoid Y] (f : ℕ → Y) (x n : ℕ) :=
  ∑ j ∈ Finset.range n, f (x+j)

theorem sum_parts {Y : Type} [AddCommMonoid Y] (f : ℕ → Y) (w k : ℕ) :
    (∑ i ∈ Finset.range k, partSum f (i*w) w) = ∑ j ∈ Finset.range (k*w), f j := by
  induction k with
  | zero => simp
  | succ k h => rw [sum_range_succ,h,Nat.succ_mul,sum_range_add];rfl

theorem part_sum {Y : Type} [AddCommMonoid Y] (f : ℕ → Y) (w k : ℕ) :
    partSum f k w + partSum f (k+w) w = partSum f k (2*w) := by
  unfold partSum
  rw [two_mul,sum_range_add]
  simp only [Nat.add_assoc]

theorem positive_sum (f : ℕ → ℝ) (w k l : ℕ) (h : 0 < w) (r : k+w ≤ l)
    (a : ∀ i < l, 1 ≤ f i) : 1 ≤ partSum f k w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [partSum,sum_range_succ]
  exact (a (k+n) (by omega)).trans (le_add_of_nonneg_left
    (sum_nonneg fun _ x => zero_le_one.trans (a _ (by have := mem_range.mp x;omega))))

theorem bulk_slice (Q S : Tape F) (k w : ℕ) (a : ∀ j < w, Q (k+j) = S j) :
    bulks S w = partSum (fun i => if Held.Online.tag (Q i) = 0 then 1 else 0) k w := by
  unfold bulks Flex.hits partSum
  apply sum_congr rfl
  intro i h
  dsimp only
  rw [a _ (mem_range.mp h)]
  split_ifs <;> rfl

/-! Partition the two metered histories into exactly the subcalls required at each stop. Both halves of the numerical calls and each clock block are included. -/
namespace Track
variable {a₃ : Track F}

def length (a : Track F) := half a.top a.wide
def cell (a : Track F) (δ : ℝ) (j : ℕ) := Held.Online.price δ (fetch F) a.history 1 j
def frontCost (a : Track F) (δ : ℝ) (i : ℕ) := partSum (a.cell δ) (a.pos i) a.length
def backCost (a : Track F) (δ : ℝ) (i : ℕ) := partSum (a.cell δ) (a.middle i) a.length
def alarmCost (a : Track F) (p : Relay.Scan F) (i : ℕ) :=
  partSum (a.bill p) (count a.start i) (period a.start)
def areaCost (a : Track F) (δ : ℝ) :=
  meterFee δ a.high a.cols a.window a.stops

theorem positive (a : Track F) : 0 < a.length := by unfold length half;omega

theorem in_front (h : i₀ < a₃.stops) : a₃.pos i₀ + a₃.length ≤ a₃.pos a₃.stops :=
  (edge (m:=a₃.top) (n:=a₃.wide) h).le

theorem in_back (h : i₀ < a₃.stops) : a₃.middle i₀ + a₃.length ≤ a₃.pos a₃.stops := by
  have e := cut_le (a₃:=a₃) (i₀:=i₀+1) h
  unfold pos at *
  rw [width_succ] at e
  unfold middle midpoint length;omega

theorem in_alarm (h : i₀ < a₃.stops) : count a₃.start i₀ + period a₃.start ≤ a₃.calls := by
  rw [← count_succ]
  exact Nat.mul_le_mul_left _ h

theorem front_one (h : i₀ < a₃.stops) : 1 ≤ a₃.frontCost δ i₀ :=
  positive_sum _ _ _ _ a₃.positive (in_front h) (fun _ _ => one_price)

theorem back_one (h : i₀ < a₃.stops) : 1 ≤ a₃.backCost δ i₀ :=
  positive_sum _ _ _ _ a₃.positive (in_back h) (fun _ _ => one_price)

theorem alarm_one (h : i₀ < a₃.stops) : 1 ≤ a₃.alarmCost p₁ i₀ :=
  positive_sum _ _ _ _ period_pos (in_alarm h) (fun _ _ => Relay.fee_one ..)

theorem Sound.alarms (x : a₃.Sound) (e : Relay.Performs p₁ c₀) :
    ∑ j ∈ Finset.range a₃.stops, a₃.alarmCost p₁ j ≤
      (clockFee c₀ a₃.high a₃.cols a₃.window a₃.stops:ℝ) := by
  unfold alarmCost count
  simp_rw [Nat.mul_comm (period a₃.start)]
  rw [sum_parts,Nat.mul_comm a₃.stops]
  exact x.invoice e

theorem Sound.boards (x : a₃.Sound) (d : 0 < δ) :
    (∑ i ∈ Finset.range a₃.stops, (a₃.frontCost δ i + a₃.backCost δ i)) +
      Held.Online.terminal δ (fetch F) a₃.history 1 ≤ a₃.areaCost δ := by
  have e := (x.valid.tally δ).trans (x.price _ d.le)
  unfold frontCost backCost middle midpoint pos length widthAt
  simp_rw [part_sum]
  rw [sum_parts]
  exact e

end Track

end Timeline
end Uncut

end NR53.Phys
