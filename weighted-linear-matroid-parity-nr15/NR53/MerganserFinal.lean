import NR53.RobinBody

/-! At the last event the next guide need not exist. Charge every final release to the unprocessed portion of its old bucket list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}
variable {q₅ : Pocket F} {t₉ : Mem (ℕ × F)} {r₆ : Held.Frame F}
  {j₁ : Ids}
variable {r₉ : Mem F} {θ₁ : Mem (Pile F)}
  {w₉ : Mem ℕ × Mem F} {c₉ : ℤ} {a₈ : Front.Data F}
open Archive.Wide Initial
variable {pops₈ : Mem ℕ} {keys₈ : Basket} {s₈ : Archive.Wide.Seed F}
   {j₈ : ℕ} {B₉ : ℕ}

theorem final_root (g : ColdRows w x₀ pops₈) (B : Basket) (i : Fin n) (e : i ∈ w.openingRoots) :
    Archive.Wide.reads B pops₈ i.val ≤ outstanding w x₀ B i := by
  have u := (mem_filter.mp e).2.1
  have h : w.guide.stage.level i ≠ 2 := by rw [w.shortening i u];decide
  have b := (old_pop w i h).1
  rw [popIncrement,ite_eq_left u] at b
  rw [outstanding,ite_eq_right h,← b,sum_range_succ]
  apply LE.le.trans _ (Nat.le_add_left ..)
  rw [b,g.count i h,(mem_filter.mp e).2.2]
  exact le_rfl

theorem last_amount (g : ColdRows w x₀ pops₈) (B : Basket)
    (q : Log.Listed d₉ w.openingRoots) (b : d₉.1 ≤ w.openingRoots.card)
    (pins : Mem ℕ) (h : Mem (Pile F)) :
    amount (offer n d₉ B x₀ pins pops₈ h) ≤ unopened w x₀ B + n + 1 := by
  have f : NR53.Tape.expense d₉ (Archive.Wide.reads B pops₈) ≤ unopened w x₀ B := by
    rw [expense_roots q b]
    exact (sum_le_sum (fun i r => final_root g B i r)).trans
      (sum_le_sum_of_subset (subset_univ _))
  have y : d₉.1 ≤ n := b.trans (by simpa only [Fintype.card_fin] using card_le_univ w.openingRoots)
  rw [amount,readTime_eq]
  exact Nat.succ_le_succ (Nat.add_le_add f y)

end NR53.Front.Look.ScanEnv
