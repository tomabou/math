import NR15.Flag.VirtualCount
import NR15.Flag.VirtualRoutes
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Run NR15.Root.Mid NR15.Flag.Glass NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {δ : ℝ}



abbrev Fill (F : Type) := Shelf F × Notes

theorem paid_number (x : ι → Fill F) (t : Budget T)
    (a : ∀ i, (((x i).1.old.1:ℝ)+1)*((x i).2.1.1+1) ≤ T i) :
    Paid F x (fun i => number (x i).1 (x i).2) T := by
  let n := fun i => (x i).1.old.1 + 1
  let w := fun i => ((x i).2.1.1:ℝ)+1
  have b : Budget w := fun _ => le_add_of_nonneg_left (by positivity)
  have h : Fixed F (fun x : Fill F => x.1.old.1 + 1) := by circuit
  refine Paid.tabulate (n:=n) (base:=fun _ => 0) (f:=fun i => old (x i).1 (x i).2)
    t b 1 (by simpa [n,w] using a) (h.paid x t) ((Fixed.num 0).paid _ t) ?_
  let z := fun j : NR53.Tick n => (x j.1,j.2.val)
  have u : Budget (fun j : NR53.Tick n => w j.1) := fun _ => b _
  have e : Fixed F (fun y : Fill F × ℕ => ((y.1.2,y.2,y.1.1.width) : Ask)) := by circuit
  exact (e.paid z u).seq (paid_rank _ u (fun _ => le_add_of_nonneg_right zero_le_one))

theorem paid_extra (x : ι → Notes) (t : Budget T)
    (a : ∀ i, ((x i).1.1:ℝ)*((x i).1.1+1) ≤ T i) :
    Paid F x (fun i => extra (x i)) T := by
  let n := fun i => (x i).1.1
  let w := fun i => ((x i).1.1:ℝ)+1
  have b : Budget w := fun _ => le_add_of_nonneg_left (by positivity)
  have h : Fixed F (fun x : Notes => x.1.1) := by circuit
  refine Paid.tabulate (n:=n) (base:=fun _ => 0)
    (f:=fun i j => add (x i) ((x i).1.2 j)) t b 1 (by simpa [n,w] using a)
    (h.paid x t) ((Fixed.num 0).paid _ t) ?_
  let z := fun j : NR53.Tick n => (x j.1,j.2.val)
  have u : Budget (fun j : NR53.Tick n => w j.1) := fun _ => b _
  have e : Fixed F (fun y : Notes × ℕ =>
      ((y.1,(y.1.2 (y.1.1.2 y.2)).1,y.1.1.2 y.2) : Ask)) := by circuit
  exact (e.paid z u).seq (paid_rank _ u (fun _ => le_add_of_nonneg_right zero_le_one))

def bill (z : Shelf F) : ℕ :=
  (z.width+z.old.1+(roster z).1+1) * ((roster z).1+1)

variable {x : ι → Shelf F × ℕ}
theorem paid_routes (t : Budget T) (a : ∀ i, (bill (x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => routes (x i).1 (x i).2) T := by
  have v (i) : (((x i).1.width:ℝ)+(x i).1.old.1+(roster (x i).1).1+1)*
      ((roster (x i).1).1+1) ≤ T i := by simpa only [bill,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using a i
  have h := paid_noted x t
    (fun i => by
      apply le_trans _ (v i)
      rw [mul_comm]
      apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) ((x i).1.width),Nat.cast_nonneg (α:=ℝ) (roster (x i).1).1])
    (fun i => by
      apply le_trans _ (v i)
      apply le_trans _ (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (by positivity)))
      exact ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right zero_le_one))
  refine h.pair (((Fixed.var.fst.paid x t).pair h).seq (paid_number _ t ?_) |>.pair
    (h.seq (paid_extra _ t ?_)))
  · intro i
    change (((x i).1.old.1:ℝ)+1)*((roster (x i).1).1+1) ≤ _
    apply le_trans _ (v i)
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) ((x i).1.width),Nat.cast_nonneg (α:=ℝ) (roster (x i).1).1]
  intro i
  change ((roster (x i).1).1:ℝ)*((roster (x i).1).1+1) ≤ _
  apply le_trans _ (v i)
  gcongr
  exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right zero_le_one)

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

