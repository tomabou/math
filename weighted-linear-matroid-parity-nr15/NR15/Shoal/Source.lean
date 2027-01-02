import NR15.Descent.First
import NR15.Bridge.Event
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : NR53.Branched.Rescan.Renew.Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]

def hits (a : Layout p S n) (old newer : Mem Bool) :=
  {i | i ∈ a.order (chosen p old ∆ chosen p newer)}

def mask (p r n : ℕ) (v : Addr) (st : Mem Bool) (old newer : Mem Bool) :=
  Branched.bits (realSwitch ((p,r,n),v,(old,st),(newer,st)))

theorem labeled (g : Names a v) {st : Mem Bool} (q : ∀ j : Fin r, st j.val = true ↔ j ∈ S) :
    Handoff.Marked (hits a old newer) (mask p r n v st old newer) := by
  have w (o : Mem Bool) : Masks (o,st) (chosen p o) S :=
    ⟨fun _ => by simp [chosen],q⟩
  exact g.real_bits (w old) (w newer)

theorem here (i : Fin p) (t : Bool) (e : i ∈ chosen p old ∆ chosen p newer) :
    a.leg (i,t) ∈ hits a old newer := by
  change _ ∈ a.order _
  exact a.real.mpr ⟨i,e,t,rfl⟩

def source (τ : Reprice.Task (Ordinary.Name p S) n)
    (z : Cabinet F) (x : Tableau F) (old newer : Mem Bool) (P : Mouth.Scale) (H : ℕ) :
    Meter.Source F n :=
  ⟨Recording.label τ,z,Set.range (Branched.layout τ).leg,readable n x,P,H,
    hits (Branched.layout τ) old newer⟩

theorem enter (q : Challenge τ A c L J l v d old newer labels b o z x K M)
    (t : Meter.tall P H (Ridge.deck n z)) :
    Descent.Input (source τ z x old newer P H) K :=
  ⟨q.width,q.proper,⟨M,q.roots,q.physical.symm⟩,q.ordered,q.sums,q.separate,t⟩


end NR15.Shoal
