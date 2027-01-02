import NR15.Canopy.Trim
import NR53.TieLabMidObserver
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect
open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {xs ys : List (Slip F (Fin n))} {P : ℕ → Set (Fin n)}
  {u v : List (Set (Fin n))}

open NR53.Repair.Actual
theorem Sorted.job {D : Postorder.Job F} (w : Sorted n D.1) :
    Sorted n D.refreshed := by
  refine w.same rfl ?_
  intro k h
  ext i
  change (D.flags k).2.2.2.2 i.val = true ↔ (D.newFlags k).2.2.2.2 i.val = true
  change k < D.count at h
  simp only [Postorder.Job.newFlags,Postorder.Job.actions,tab_in _ _ h]

theorem Sorted.retie (w : Sorted n f) (π : Mem ℤ) : Sorted n (Retie.next n f π) :=
  Sorted.job (D:=Retie.job n f π) w

theorem Sorted.resume {π : Fin n → ℤ} (w : Sorted n f)
    (tr : Reduce.Peel.Trace n f (Gauge.fresh f π).1) :
    Sorted n (Gauge.resume f π) :=
  (w.trim tr).retie _

theorem Sorted.batch {z : Cabinet F} {x : Tableau F}
    (w : (Repair.printed z).1.1 = n)
    (tr : Reduce.Peel.Trace n (Middle.slips z) (Middle.prior n z x).2)
    (d p cap : ℕ) (v : Branched.Addr) (old newer : Mem Bool) :
    Sorted n (Middle.batch n d p cap v old newer z x).tape :=
  (Sorted.trim (collected (z:=Roll.layer z) w) tr).retie _


end NR15.Canopy
