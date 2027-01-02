import NR15.Bar.Span
import NR15.Bar.Batch
import NR15.Bar.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bar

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
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

structure PaidRead (n d N H t : ℕ) (z : Cabinet F) (x : Tableau F) : Prop where
  grant : ∃ j, Grant n z x N H j (charge N H t)
  price : mapPrice n z x ≤ (charge N H t : ℝ)
  width : (n:ℝ) ≤ charge N H t

theorem File.paid (a : File τ z x d) (u : Holds A w L J S (Branched.layout τ) d v l x)
    (q : Room n d b R N H) (r : Count n N t z)
    (v₀ : Meter.tall (Root.High.weight W j₀ d b) R (Ridge.deck n z)) (e : 0 < W) :
    PaidRead n d N H t z x := by
  have s := a.shape
  have l := q.wide
  have y := a.reader
  have k := a.stature v₀ e
  have i := allowance s y k (a.trace u) (by omega) q.floor q.setup q.rank q.tall r.depth
  exact ⟨⟨_,y,(s.opening y).trans (opening (by omega) q.rank r.clips r.depth),
     i,costs ..⟩,price s y (by omega) q.rank,
     Nat.cast_le.mpr ((show n ≤ N by omega).trans (charged ..))⟩

variable {I : Type*} {a₁ a₂ a₃ a₄ a₅ : I → ℕ} {x₁ : I → Tableau F} {z₁ : I → Cabinet F}

theorem run (u : ∀ i, PaidRead (a₁ i) (a₂ i) (a₃ i) (a₄ i) (a₅ i) (z₁ i) (x₁ i)) :
    Paid F (fun i => (z₁ i,x₁ i)) (fun i => pressed (a₁ i) (z₁ i) (x₁ i))
      (fun i => (charge (a₃ i) (a₄ i) (a₅ i) : ℝ)) := by
  choose j g using (fun i => (u i).grant)
  exact pay_pressed g

theorem batch_run (u : ∀ i, PaidRead (a₁ i) (a₂ i) (a₃ i) (a₄ i) (a₅ i) (z₁ i) (x₁ i))
    (p₀ cap₀ : I → ℕ) (v : I → Addr) (old newer : I → Mem Bool) :
    Paid F (fun i => (((a₁ i,a₂ i),p₀ i,cap₀ i),(v i,old i,newer i),z₁ i,x₁ i))
      (fun i => batch (a₁ i) (a₂ i) (p₀ i) (cap₀ i) (v i) (old i) (newer i) (z₁ i) (x₁ i))
      (fun i => (charge (a₃ i) (a₄ i) (a₅ i) : ℝ)) := by
  choose j g using (fun i => (u i).grant)
  exact pay_batch g (fun i => (u i).width) (fun i => (u i).price) _ _ _ _ _ _


end NR15.Bar
