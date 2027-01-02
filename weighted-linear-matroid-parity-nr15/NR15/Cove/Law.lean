import NR15.Cove.Color

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cove



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest NR53.Branched.Rescan.Renew
open NR15.Root.High.Logbook NR15.Cedar
variable {P : Branched.Sheet F} {B : Raise.Batch F} {out : Raise.Done F}
  {cost : Fin p → ℤ} {R : Request F} {z₀ : Cabinet F} {u₀ : Mem Bool} {k₀ : ℕ} 
  {D : Matrix (Fin n) (Fin n) F} {X : Tableau F} {β : Spin.Structure (Fin n)}

open NR53.Substitute.Pool NR53.Branched.Rescan.Period
variable [NeZero n]

abbrev after (r p : ℕ) (z : Depot F) (v : Addr) (l : Ordinary.Answer) (X : Tableau F)
    (n : ℕ) (z₀ : Cabinet F) (x : Tableau F) :=
  Feed.receive (sheet r p z v l l X) (pressed n z₀ x)

theorem finished (b : Receipt τ A (markedCost cost (chosen p u₀)) L J l v d k₀ z₀ x)
    (o : Branched.Filed τ D π z) (k₁ : Restart.Colors τ X)
    (e : readColors n X = rowBits n d) :
    Regular (after r p z v l X n z₀ x) := by
  let s := batch n d p 0 v u₀ u₀ z₀ x
  have h : Feed.Position (sheet r p z v l l X) s (layout τ) :=
    Feed.position o b.holds.names b.holds.mask k₁ (fun i => congrFun (b.tint.trans e.symm) i)
  have f := b.finished.1
  obtain ⟨_,_,_,_,w⟩ := b.slice (newer:=u₀)
  obtain ⟨_,g⟩ := b.archived
  obtain ⟨u,r,_⟩ := prior_law b
  refine regular (d:=d) h f ?_ (paint g w.tape u)
    (Sorted.job (D:=stageJob n (prior n z₀ x).1 (prior n z₀ x).2) r) ?_
  · rw [← w.sites.zone]
    exact w.tape.played
  intro i
  change readColors n x i = true ↔ i.val < d
  rw [b.tint]
  exact decide_eq_true_iff

theorem wide (b : Receipt τ A w L J l v d k₀ z₀ x) :
    Reduce.Peel.Wide n (pressed n z₀ x).2.1 := by
  let j := stageJob n (prior n z₀ x).1 (prior n z₀ x).2
  intro k h
  have t : k < j.count := h
  have e : Reduce.Peel.zone n (pressed n z₀ x).2.1 k = Reduce.Peel.zone n (prior n z₀ x).2 k := by
    ext i
    change (j.newFlags k).2.2.2.2 i.val = true ↔ _
    rw [Postorder.Job.newFlags,tab_in _ _ t,Postorder.Job.actions,tab_in _ _ t]
    rfl
  rw [e]
  exact (prior_law b).2.2 k h


end NR15.Cove
