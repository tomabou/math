import NR15.Delta.Common
import NR15.Survey.Total
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}


structure Extracted (n : ℕ) (f g : Replace.Packet F) (u : ℕ → ℕ) : Prop where
  bound : ∀ l < g.1, u l < f.1
  same : ∀ l < g.1, Old.area n f (u l) = Old.area n g l
  order : ∀ k l, k < l → l < g.1 → u k < u l

theorem extracted (d : Reduce.Peel.Trace n f g) : ∃ u, Extracted n f g u := by
  obtain ⟨xs,p,q⟩ := d
  have j := Canopy.domains xs
  have b : (broad (Fold.fold xs)).Sublist (Fold.fold xs) := List.filter_sublist
  obtain ⟨u,k,e,h⟩ := placement (names_read p.2) (names_read q.2) ((b.map _).trans j.1)
  rw [List.length_map] at h e k
  rw [List.length_map] at k
  rw [← p.1,← q.1] at k
  rw [← q.1] at h e
  exact ⟨u,k,e,h⟩

theorem Extracted.refresh {job : Postorder.Job F} (c : Extracted n f job.1 u) :
    Extracted n f job.refreshed u := by
  refine ⟨c.bound,?_,c.order⟩
  intro k h
  rw [c.same k h]
  ext i
  change (job.flags k).2.2.2.2 i.val = true ↔ (job.newFlags k).2.2.2.2 i.val = true
  change k < job.count at h
  simp only [Postorder.Job.newFlags,Postorder.Job.actions,tab_in _ _ h]

theorem Extracted.depth (c : Extracted n f g u) (i : Fin n) (b : k < g.1) :
    count g i k ≤ count f i (u k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have e := Nat.lt_of_succ_lt b
    have j := c.order k _ (Nat.lt_succ_self _) b
    by_cases h : i ∈ Q k
    · rw [succ h]
      exact (Nat.succ_le_succ (ih e)).trans (inc (by rw [c.same k e]; exact h) j)
    rw [equal h]
    exact (ih e).trans (mono _ _ j.le)


end NR15.Root.High.Logbook
