import NR15.Flag.PushCore
import NR15.Flag.PushCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Stairs.Lift
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (L rich logarithm)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ : ℝ}
    {B : ℕ}


variable (w : Input F)

structure Ready : Prop extends Can w where
  sh : Shape (N w) (H w) (M w)
  hm : 1 ≤ m w
  hm₁ : m w ≤ M w
  u : (request w).n ≤ N w
  rows : Compact.Size (request w).bits (request w).n + (request w).2.D.1 + 1 ≤ H w * H w
  cuts : (request w).2.scope.depth ≤ N w

variable {w}
theorem Ready.cost (v : Ready w) (dt : 0 < δ) :
    Lens.Request.Cost (request w) δ (envelope δ (N w) (H w) (M w) B 0) :=
  rate (z:=request w) dt v.sh v.hm v.hm₁ v.u v.rows v.cuts

theorem paid (X : ι → Input F) (dt : 0 < δ) (a : ∀ i, Ready (X i))
    (B : ι → ℕ) :
    Paid F X (fun i => data (X i)) (fun i => envelope δ (N (X i)) (H (X i)) (M (X i)) (B i) 0) := by
  let W := fun i => envelope δ (N (X i)) (H (X i)) (M (X i)) (B i) 0
  have u : Budget W := fun i =>
    ((a i).sh.bounds dt).one.trans ((a i).sh.envelope_base dt)
  have q : Paid F X X W := Paid.input
  have b : Fixed F (blank (F:=F)) := by circuit
  have p : Paid F X (fun i => patch (X i)) W :=
    (b.paid X u).seq (Insert.paid _ dt u (fun i => (a i).insert)
      (fun i => (a i).sh.envelope_idle dt) (fun i => base dt (a i).sh))
  have v : Fixed F (vote (F:=F)) := by circuit
  have r : Paid F X (fun i => request (X i)) W :=
    (q.pair p).seq (v.paid _ u)
  exact r.pair (r.seq (Lens.Request.paid _ dt (fun i => (a i).ask) (fun i => (a i).cost dt)))

end NR15.Stairs.Lift

