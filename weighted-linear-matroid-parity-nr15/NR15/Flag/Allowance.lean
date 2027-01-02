import NR15.Flag.CoastHit
import NR15.Flag.Stamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
variable {v : Point c p d K} {w : Point c p e K'}
    {B : Port v} {D : Port w}
variable {L : Labels} {s : Session B L}
    {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
    {Z : Sweep.Output F} (A : Win.Ledger (s.scene ok pos) Z)

theorem Port.awake (B : Port v) (g : a.Valid) :
    Pulse.Face.Awake (world d) B.V d.τ Sum.inl a.flips :=
  Retire.awake B.base B.full B.begins
    (Ordered.awake d.q d.c d.opened.unique B.reg g.tight B.agree)

theorem Port.clean (B : Port v) (a : Change d e) :
    Ridge.Clean B.base (fun j => d.τ.fst (Sum.inl j)) a.flips a.hit := by
  intro q h
  refine Set.disjoint_left.mpr ?_
  intro i y k
  have u := Ordered.disjoint_hit (B:=a.flips) (X:=a.rest)
    B.begins B.inc (Fold.wide (q:=q) (p:=B.base) le_rfl (Fold.depth B.base q))
  exact Set.disjoint_left.mp (u fun b => h (by
    obtain ⟨l,m⟩ := b
    exact ⟨l,mem_filter.mpr ⟨(mem_filter.mp m).1,Fold.in_body.mpr (mem_filter.mp m).2⟩⟩))
    (Fold.in_body.mp y) k

theorem bounded : A.asset ≤ Parameters.capital c p := by
  have l : logFactor d.n ≤ logFactor (total p) := Nat.log_mono_right (Nat.add_le_add_right v.dims 2)
  exact (A.meter.bound B.inc v.depth v.toSized.pos v.dims v.width).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (by omega)))

def allowance (p : Size) (a : Change d e) :=
  Ridge.Meter.allowance (total p) (rank p) (radius p) #a.flips (a.waste p)

theorem gained {s' : Session D (advance p a K' L)} {Y : Sweep.Output F}
    (g : Win.Change (s.scene ok pos) (s'.scene ok pos) a.log a.hit a.σ a.L)
    (x : a.Valid) (A' : Win.Ledger (s'.scene ok pos) Y)
    (h : ∀ q r, g.Echo A q (A'.book q r)) :
    A.asset + A.spent (Ridge.cut B.base a.log) +
        A'.spent (Ridge.base B.base D.base a.log a.σ) ≤
      A'.asset + allowance p a :=
  Ridge.Meter.change B.base D.base B.inc x.retained (B.clean a)
    (A.allows (B.awake x) a.log (total p) (rank p) (radius p)) v.dims v.width
    w.dims w.width (g.paired_meter A A' h)

end NR15.Flag.Aux.Epoch
