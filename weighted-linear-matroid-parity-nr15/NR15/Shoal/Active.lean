import NR15.Shoal.Link
import NR15.Tier.UfBill
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

variable {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

theorem inside (a : BoardReady τ A w L J l s α q A₀) {i : Fin n}
    (g : s.run.old n i ≠ s.run.start n i) :
    i ∈ hits (Branched.layout τ) s.input.old s.input.next := by
  change s.input.fees i.val ≠ (s.input.fill s.pairs).2.2 i.val at g
  rw [a.count] at g
  exact (Branched.layout τ).real.mpr (Raise.changed_leg a.holds.names g)

theorem active_size (e : Exposed n d z u)
    (v : Bounded P u (hits (Branched.layout τ) s.input.old s.input.next) W H)
    (g : s.heads = (Repair.printed z).2.1)
    (a : BoardReady τ A (s.oldCost p c) L J l s α q A₀)
    (w : Review.Prepared s.run (Branched.layout τ) α (readable n s.start) (readColors n s.start))
    (k : ℕ) (b : k ∈ s.run.active) : s.run.cols k ≤ W := by
  obtain ⟨y,h⟩ := Review.Data.active_mem.mp b
  obtain ⟨x,t⟩ := Review.Data.live.mp y
  obtain ⟨_,_,_,f⟩ := w.focus x t
  letI : NeZero (s.run.ids k).1.1 := ⟨f.nonempty.ne'⟩
  obtain ⟨i,m,u₀⟩ := f.hot h
  have z₀ := (v _ (inside a u₀)).1
  have l := (f.area i).mp m
  have r : s.run.mark k = members n (Repair.printed z).2.1 (s.run.key k) := by
    rw [Review.Data.mark,w.width,← g]
    rfl
  rw [r,members,tab_in _ _ i.isLt,decide_eq_true_eq] at l
  refine le_trans f.order.width.symm.le ?_
  rw [r,active_slot e l]
  exact z₀


end NR15.Shoal
