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

def floor (d : ℕ) (y : Panel F) : Cabinet F :=
  ((((((y.1.dims.1,d),y.1.pin,fun _ _ => 0,fun _ => 0),y.1.price),0,0,fun _ => 0),0,fun _ _ => 0),
    y.1.stack)

structure Exposed (n d : ℕ) (z : Cabinet F) (u : Bank.Old F n) : Prop where
  width : (Repair.printed z).1.1 = n
  rows : (Repair.printed z).1.2 = d
  proper : Proper n z
  owner : currentPin n z = u.owner
  price : evalAt n z.1.1.1.2 = u.price
  pile : piles n z = u.pile

theorem expose (w : Valid X m y u) (d : ℕ) : Exposed n d (floor d y) u := by
  have a := w.shown.board
  have f : currentPin n (floor d y) = u.owner := by
    funext i
    change (if q : y.1.pin i.val < n then (⟨_,q⟩ : Fin n) else i) = u.owner i
    simp only [a.pin,dite_eq_left (u.owner i).isLt]
  refine ⟨a.width,rfl,?_,f,a.price,a.stack⟩
  intro i
  rw [f];exact a.pin i

theorem Exposed.equate {z' : Cabinet F} (w : Exposed n d z u)
    (e : (Repair.printed z').1.2 = d) : shade n z = shade n z' := by
  rw [shade,shade,e,w.rows]


end NR15.Shoal
