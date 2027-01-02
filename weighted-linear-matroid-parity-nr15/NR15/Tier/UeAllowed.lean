import NR15.Tier.UeSolver
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h d k : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {S : Selection r} {book : Layout p S n} {v : Addr} {X : Tableau F}
  {L : Prices r h} {c : Fin p → ℤ} {J Z Y V : Selection p}
  {α β : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {i j : Fin p} {x : Fin n} {b : Bool}
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {A : Mat F r p} {l : Answer} {w : Fin p → ℤ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F} {δ : ℝ} {E : ℕ}
variable {B : Batch F}


variable {a : ι → Batch F}

theorem small_increase {a : Input} (g : Names book a.1) (x : Fin n) :
    (a.fill p).2.2 x.val ≤ a.fees x.val + 8 := by
  by_cases h : x ∈ Set.range book.leg
  · obtain ⟨⟨i,b⟩,rfl⟩ := h
    rw [on_leg g]
    exact add_le_add le_rfl (by unfold Input.inc;split <;> decide)
  rw [off_legs g h le_rfl]
  omega

theorem Valid.gentle (t : Valid B book α q A c L J V l) : B.run.Gentle := by
  intro i h
  have e : B.run.width = n := t.size
  let x : Fin n := ⟨i,h.trans_eq e⟩
  change (B.input.fill B.pairs).2.2 x.val ≤ B.input.fees x.val + 8
  rw [t.count]
  exact small_increase t.holds.names _

structure Smooth (B : Batch F) : Prop where
  allowed : Allowed B
  gentle : B.run.Gentle

theorem Valid.smooth [NeZero n] (t : Valid B book α q A c L J V l) : Smooth B :=
  ⟨t.allowed,t.gentle⟩

abbrev Batch.measure (B : Batch F) := B.hot_charge Review.Data.boundFee

theorem sprint_run (g : HotSolves solver) (s : ∀ i, Smooth (a i)) :
    Paced F a (fun i => Review.hot_output solver (a i).run)
      (fun i => (a i).measure) (fun i => (a i).delay) := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  exact hot_paced_run Review.Data.boundFee_nonneg j g (Review.service j g)
    (fun i => (s i).gentle) (fun i => (s i).allowed)

theorem sprint (g : HotSolves solver) (s : ∀ i, Smooth (a i)) :
    Paced F a (fun i => (a i).changes solver)
      (fun i => (a i).measure) (fun i => (a i).delay) := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  exact hot_paced Review.Data.boundFee_nonneg j g (Review.service j g)
    (fun i => (s i).gentle) (fun i => (s i).allowed)

theorem sprint_revise (g : HotSolves solver) (s : ∀ i, Smooth (a i))
    (l : ι → Mem Bool) (D : ι → NR15.Chart.Marks F) :
    Paced F (fun i => (a i,l i,D i)) (fun i => (a i).hot_revise solver (l i) (D i))
      (fun i => (a i).measure) (fun i => (a i).delay) := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  exact hot_paced_revise Review.Data.boundFee_nonneg j g (Review.service j g)
    (fun i => (s i).gentle) (fun i => (s i).allowed) l D

end NR53.Branched.Rescan.Renew.Raise
