import NR15.Boat.Double
import NR15.Root.HiPayCourier
import NR15.Run.Compile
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


open NR15.Flag
variable {I : Type*} {Y : Type} {a : I → Y} {T : I → ℝ} {s : I → Bundle F} {z : I → Table F}

def Fare (n d : ℕ) (π : Table F) (t : ℝ) :=
  1 ≤ t ∧ (Aux.height π:ℝ) ≤ t ∧ (n:ℝ) ≤ t ∧
  (Aux.height π:ℝ) * n ≤ t ∧
  (d:ℝ) ≤ t ∧ (Aux.width π:ℝ) ≤ t ∧ (d:ℝ) * Aux.width π ≤ t

theorem paid_dispatch (w : Paid F a s T) (q : Paid F a z T)
    (r : ∀ i, Fare (s i).1.1 (s i).1.2 (z i) (T i)) :
    Paid F a (fun i => dispatch (s i) (z i)) T := by
  have b : Budget T := fun i => (r i).1
  have g : Fixed F (fun _ : Y => fun _ : ℕ => (0:F)) := by circuit
  have e := w.fst.fst.pair (w.fst.snd.pair (w.snd.fst.pair ((g.paid a b).pair q)))
  have h := e.seq (Courier.pay_amend (fun i => r i))
  have v := w.fst.fst.pair (w.fst.snd.pair (w.snd.snd.fst.pair (w.snd.snd.snd.pair h)))
  exact v.seq (Courier.pay_amend (fun i => r i))


end NR15.Boat
