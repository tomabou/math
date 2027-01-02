import NR15.Boat.Real

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boat

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR53.Skew Wedge Wedge.Spin Phys Front Branched
open NR15.Root.High NR15.Log NR15.Flag.Aux
open NR53.Phys.Reader NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n d p r k m l w : ℕ} [NeZero n]
  {i j : Fin n} {G A C D : Matrix (Fin n) (Fin n) F} {c : Mem F} {op : Sparse.Diagonal F}
  {Z : ℕ → Fin n → F} {π : Table F} {X : Set (Fin n)}
  {S : Selection r} {t : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) n}
  {x : Tableau F} {f : Replace.Packet F} {z : Cabinet F}


abbrev Bundle (F : Type) := (ℕ × ℕ) × Courier.Mix F × Courier.Mix F × Mem F
def dispatch (u : Bundle F) (π : Table F) :=
  let n := u.1.1
  let d := u.1.2
  let ρ := Courier.amend n d u.2.1 (fun _ => 0) π
  Courier.amend n d u.2.2.1 u.2.2.2 ρ

def relocate (G D : Matrix (Fin n) (Fin n) F) :=
  (Courier.change D).comp (Courier.change G)

structure Double (X : Set (Fin n)) (C A : Matrix (Fin n) (Fin n) F)
    (d : ℕ) (s : Bundle F) (G D : Matrix (Fin n) (Fin n) F) : Prop where
  dims : s.1 = (n,d)
  near : Courier.Status G (fun _ => 0) X d s.2.1
  inner : Internal (fun i => i ∈ X) G
  far : Courier.Status D s.2.2.2 X d s.2.2.1
  raw : A = Logbook.cut s.2.2.2 (Repair.transport D (Repair.transport G C))

namespace Double
variable {s : Bundle F} (a : Double X C A d s G D)
include a

theorem deliver (v : Stored C d Z π) (r : Supported π Z X) :
    Updated A d (relocate G D) Z π (dispatch s π) := by
  have q := a.near.delivers v r
  rw [cleared] at q
  have w := a.far.delivers q.2 (stays a.inner r)
  rw [a.raw,dispatch,a.dims]
  exact ⟨w.1.trans q.1,w.2⟩

theorem fix (h : G i = axis F i) (b : D i = axis F i) :
    relocate G D (axis F i) = axis F i := by
  rw [relocate,LinearMap.comp_apply,Courier.fixes a.near.unit h,Courier.fixes a.far.unit b]

end Double

end NR15.Boat
