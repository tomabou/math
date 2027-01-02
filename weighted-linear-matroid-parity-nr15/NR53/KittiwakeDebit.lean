import NR53.KittiwakeMark
import NR53.OuzelRead
import NR53.FrostBucket

/-! Charge one bucket to each still reachable pop depth of every cold axis. No accounting is required after that axis becomes hot. -/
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
open Archive.Wide Initial
variable {pops pins : Mem ℕ} {d roots : Ids} {mask : Mem Bool}
  {B : Basket} {s : Archive.Wide.Seed F}
  {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {a₁ : Filing} {raw : Mem (Pile F)}

def outstanding (w : Look R x P) (x₀ : Cabinet F) (B : Basket) (i : Fin n) :=
  if w.guide.stage.level i = 2 then 0 else
    ∑ j ∈ Finset.range (x.2 i.val).2.1, (B i.val ((x₀.2 i.val).2.1 - (j+1))).1

def unopened (w : Look R x P) (x₀ : Cabinet F) (B : Basket) :=
  ∑ i : Fin n, outstanding w x₀ B i

theorem unopened_init (w : Look R x P) (B : Basket) :
    unopened w x B ≤ inventory n (fun i => (x.2 i).2.1) B := by
  unfold unopened inventory
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  rw [outstanding]
  split
  · exact Nat.zero_le _
  let h := (x.2 i.val).2.1
  let r := fun j => h - (j+1)
  have f : Set.InjOn r (Finset.range h) := by
    intro a p b q e
    have a₀ := mem_range.mp p
    have b₀ := mem_range.mp q
    unfold r at e
    omega
  have g : (Finset.range h).image r ⊆ Finset.range h := by
    intro z e
    obtain ⟨j,t,rfl⟩ := mem_image.mp e
    rw [mem_range] at t ⊢
    unfold r
    omega
  calc
    _ = ∑ z ∈ (Finset.range h).image r, (B i.val z).1 := (sum_image f).symm
    _ ≤ _ := sum_le_sum_of_subset g

theorem outstanding_step (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (g : ColdRows w x₀ pops) (B : Basket) (i : Fin n) :
    (if i ∈ w.openingRoots then Archive.Wide.reads B pops i.val else 0) +
      outstanding v x₀ B i ≤ outstanding w x₀ B i := by
  have a : outstanding v x₀ B i ≤
      ∑ j ∈ Finset.range ((hopBack x).2 i.val).2.1, (B i.val ((x₀.2 i.val).2.1 - (j+1))).1 := by
    unfold outstanding
    split
    · exact Nat.zero_le _
    exact le_rfl
  by_cases h : w.guide.stage.level i = 2
  · have k : i ∉ w.openingRoots := fun t => by
      have := w.shortening i (mem_filter.mp t).2.1
      omega
    simp only [outstanding,h,w.grows v _ h,ite_true,ite_eq_right k,add_zero,le_refl]
  have b := (old_pop w i h).1
  apply le_trans (Nat.add_le_add_left a _)
  rw [outstanding,ite_eq_right h]
  by_cases u : w.opening (w.parts.ofAxis i)
  · rw [popIncrement,ite_eq_left u] at b
    rw [← b,sum_range_succ,Nat.add_comm]
    apply Nat.add_le_add_left
    split
    next e =>
      rw [b,g.count i h,(mem_filter.mp e).2.2]
      exact le_rfl
    exact Nat.zero_le _
  have q : i ∉ w.openingRoots := fun z => u (mem_filter.mp z).2.1
  rw [popIncrement,ite_eq_right u,add_zero] at b
  rw [ite_eq_right q,zero_add,b]

/-! The root list is injective and has exactly the required image. The actual inner visit count is bounded by the decrease in outstanding bucket credits. -/
theorem expense_roots (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card) (u : ℕ → ℕ) :
    NR53.Tape.expense roots u = ∑ i ∈ w.openingRoots, u i.val := by
  have d := simple_listed a b
  have f : Set.InjOn roots.2 (Finset.range roots.1) :=
    fun i l j r h => d i (mem_range.mp l) j (mem_range.mp r) h
  have g : (Finset.range roots.1).image roots.2 = w.openingRoots.image Fin.val := by
    ext j
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨k,q,rfl⟩
      exact listed_root a b ⟨k,mem_range.mp q,rfl⟩
    rintro ⟨i,q,rfl⟩
    obtain ⟨k,h,t⟩ := (a i).mp q
    exact ⟨k,mem_range.mpr h,t⟩
  rw [NR53.Tape.expense,← sum_image f,g,sum_image Fin.val_injective.injOn]

theorem unopened_step (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (g : ColdRows w x₀ pops) (B : Basket)
    (a : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card) :
    NR53.Tape.expense roots (Archive.Wide.reads B pops) + unopened v x₀ B ≤
      unopened w x₀ B := by
  have h := sum_le_sum (s:=univ) (fun i _ => outstanding_step v g B i)
  rw [sum_add_distrib,← sum_filter] at h
  rw [expense_roots a b]
  simpa only [unopened,filter_mem_eq_inter,univ_inter] using h

end NR53.Front.Look.ScanEnv
