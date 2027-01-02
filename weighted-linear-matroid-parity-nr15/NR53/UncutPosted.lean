import NR53.UncutSignals
import NR53.SwingDates
import NR53.UncutInvoice

/-! Each clock output is used once. The list is taken in increasing order of stops and its length is bounded by the number of actual printed entries. -/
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

def records (a : Track F) (p : Relay.Scan F) (i : ℕ) : ℕ → List Alarm.Record
  | 0 => []
  | k+1 => a.report p i :: records a p (i+1) k

theorem rec_len : (a₃.records p₁ i₀ k₀).length = k₀ := by
  induction k₀ generalizing i₀ with
  | zero => rfl
  | succ k ih => rw [records,List.length_cons,ih]

theorem rec_size :
    ((a₃.records p₁ i₀ k₀).map Prod.fst).sum =
      ∑ j ∈ range k₀, (a₃.report p₁ (i₀+j)).1 := by
  induction k₀ generalizing i₀ with
  | zero => simp [records]
  | succ k ih =>
    rw [records,List.map_cons,List.sum_cons,ih,sum_range_succ',add_comm _ (a₃.report p₁ (i₀+0)).1,
      Nat.add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show i₀+1+j = i₀+(j+1) by omega]

theorem positive_steps {ops : Mem Relay.Order} {ref : Mem (Front.Drive F)}
    {y : Mem (Grid F)} {u : Alarm.Plan} {c : Relay.Cache}
    (v : Relay.Script u ops ref y z c i₀ i₁ k₀) :
    ∀ i < k₀, 0 < leftTime (hopBack^[i] z) := by
  induction v with
  | done => intro i h;omega
  | more p _ _ _ _ _ _ ih =>
    rintro (_|i) e
    · exact p
    rw [Function.iterate_succ_apply]
    exact ih i (by omega)

theorem Sound.dated (v : a₃.Sound) (e : Relay.Performs p₁ c₀) (h : i₀+k₀ ≤ a₃.stops) :
    Dated (hopBack^[i₀] a₃.start) (a₃.records p₁ i₀ k₀) := by
  induction k₀ generalizing i₀ with
  | zero => exact .nil
  | succ k ih =>
    have l : i₀ < a₃.stops := by omega
    rw [records]
    refine .cons (positive_steps v.script i₀ l) (v.result e l).2.2 ?_
    rw [← Function.iterate_succ_apply' hopBack i₀]
    exact ih (by omega)

theorem pulse_inj (z : Cabinet F) : Function.Injective (pulse z) := by
  intro i j e
  have y := congrArg (fun k => phase z k) e
  exact pulse_phase.symm.trans (y.trans pulse_phase)

/-! Charge the entire list supplied to the ranked scans to the clock's actual outputs, at distinct indices of its journal. -/
theorem printed_at :
    Relay.printed (signals a₃.start (pulse a₃.start i₀))
        (a₃.journal p₁ (pulse a₃.start i₀+1)) = (a₃.report p₁ i₀).1 := by
  rw [Relay.printed,at_pulse.1,pulse_next,ite_eq_left (by rfl)]
  rfl

theorem total_list : ((a₃.records p₁ 0 a₃.stops).map Prod.fst).sum ≤
    Relay.listings p₁ (initial a₃.start) (signals a₃.start) a₃.snapshots a₃.calls := by
  let m := (Finset.range a₃.stops).image (pulse a₃.start)
  have e : m ⊆ Finset.range a₃.calls := by
    intro i h
    obtain ⟨j,a,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (pulse_lt (mem_range.mp a))
  let weight := fun i => Relay.printed (signals a₃.start i) (a₃.journal p₁ (i+1))
  refine le_trans (b:=∑ i ∈ m, weight i) ?_ (sum_le_sum_of_subset e)
  unfold m
  rw [rec_size,sum_image (pulse_inj _).injOn]
  apply le_of_eq
  exact sum_congr rfl fun i _ => by rw [zero_add];exact printed_at.symm

theorem Sound.total (d : a₃.Sound) (e : Relay.Performs p₁ c₀) :
    ((a₃.records p₁ 0 a₃.stops).map Prod.fst).sum ≤ 1728*(a₃.high*a₃.cols) :=
  total_list.trans (d.listing e)

end Track
end Timeline
end Uncut

end NR53.Phys
