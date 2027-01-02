import NR53.MassMeterFlow

/-! Removing any omitted command from a fetch history saves its scalar dispatch and base list cost. Keep all flush, line, and bulk terms, even those accrued on omitted commands. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {v' p' : Mem ℕ} {Q S' : Tape F} {q' : Command F} {a d f : ℕ}
open Windows.Pending (Action Hierarchy Schedule Legal Room stamps clock bulk mode fst snd adds unit common_schedule)
open Alarm.Pilot (fetch message tape_time)
open Windows.Pending (charge work one_scale coarse total last_le)
variable {δ : ℝ}

section
open Windows.Pending (localFee)
variable {x : Alarm.Pilot.Tape F}

def restrictedCost (δ : ℝ) (x : Alarm.Pilot.Tape F) (l : ℕ) :=
  (l:ℝ) + total δ x.1.1.1 x.1.1.2 x.1.2.1 (2*1)
    (prior (fetch F) x x.1.2.2) (l + lineWork (fetch F) x) (adds (actions (fetch F) x) x.1.2.2)

theorem base_price (δ : ℝ) (x : Alarm.Pilot.Tape F) (i : ℕ) :
    1 + localFee x.1.2.1 (2*1) ≤ price δ (fetch F) x 1 i := by
  rw [price,Alarm.Pilot.auxiliary,Nat.cast_one]
  apply add_le_add le_rfl
  exact (Windows.Pending.length_debit ..).trans
    ((Windows.Pending.debit_fee ..).trans (fee_cost ..))

theorem selected (u : LegalRun (fetch F) x 1) (q : S ⊆ Finset.range x.1.2.2) :
    (∑ i ∈ S, price δ (fetch F) x 1 i) + terminal δ (fetch F) x 1 ≤ restrictedCost δ x S.card := by
  let c := 1 + localFee x.1.2.1 (2*1)
  have f : ∀ s : Finset ℕ, ∑ i ∈ s, (price δ (fetch F) x 1 i - c) =
      (∑ i ∈ s, price δ (fetch F) x 1 i) - (s.card:ℝ)*c := by
    intro s
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun i => price δ (fetch F) x 1 i - c) q
    (fun i _ _ => sub_nonneg.mpr (base_price ..))
  rw [f,f,card_range] at g
  have e := u.tally δ
  have z : plan δ (fetch F) x 1 = restrictedCost δ x x.1.2.2 := by rw [plan,tape_time];rfl
  rw [z] at e
  have a : restrictedCost δ x S.card + x.1.2.2*c = restrictedCost δ x x.1.2.2 + S.card*c := by
    unfold restrictedCost total c
    push_cast
    ring
  linarith only [a,e,g]

end

/-! A sparsely sampled execution pays for its own dispatches, plus all pair and bulk changes and every potential refresh of the original schedule. -/
theorem sampled_plan (h : 0 ≤ δ) (x : Room m n s) (e : m ≤ n)
    (u : S.card ≤ 8*t*n) (r : m ≤ t)
    (a : localCount Q l true ≤ 2*m) (b : localCount Q l false ≤ 2*n)
    (d : bulks Q l ≤ m)
    (v : LegalRun (fetch F) (replay m n s l (metered Q) B) 1)
    (q : S ⊆ Finset.range l) :
    (∑ i ∈ S, price δ (fetch F) (replay m n s l (metered Q) B) 1 i) +
      terminal δ (fetch F) (replay m n s l (metered Q) B) 1 ≤ meterFee δ m n s t := by
  let z := replay m n s l (metered Q) B
  have k : prior (fetch F) z l ≤ min t m/s := by
    rw [prior,fetch_actions,min_eq_right r]
    refine last_le (fun i j => ?_)
    exact (min_le_right _ _).trans ((count_mono Q j.le).trans d)
  have p : Windows.Pending.work m n (l + lineWork (fetch F) z)
      (adds (actions (fetch F) z) l) ≤ l+6*(m*n) :=
    effort_le (Q:=metered Q) e a b d
  have f : Windows.Pending.work m n (S.card + lineWork (fetch F) z)
      (adds (actions (fetch F) z) l) ≤ S.card+6*(m*n) := by
    unfold Windows.Pending.work at p ⊢
    omega
  exact (selected v q).trans (meter_total h x.pos x.rows u k f)

end NR53.Held.Online.Flex.Mass
