import NR53.WideLabCircuitHeadTally
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

theorem total_scan (n : ℕ) (f : ℕ → F) :
    scan 0 (fun i a => a + f i) n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

theorem fields {n : X → ℕ} {f : X × ℕ → F}
    (w : Fixed F n) (x : Fixed F f) (a : I → X) (h : Budget T)
    (l : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => ∑ j : Fin (n (a i)), f (a i,j.val)) T := by
  let z := Fixed.var (F := F) (X := (X × ℕ) × F)
  exact (w.payScan (.lit 0) (z.snd.add (z.fst.seq x)) a h l).congr
    (fun i => total_scan (n (a i)) (fun j => f (a i,j)))

theorem rows {n m : I → ℕ} {f : I → ℕ → ℕ → F} (ht : Budget T) (hu : Budget U)
    (le : ∀ i, (n i:ℝ)*(((m i:ℝ)+1)*U i) ≤ T i)
    (w : Paid F a n T)
    (t : ∃ t : X → ℕ, Fixed F t ∧ ∀ i, t (a i) = m i)
    (body : Paid F (fun s : Tick (fun q : Tick n => m q.1) => ((a s.1.1,s.1.2.val),s.2.val))
      (fun s => f s.1.1 s.1.2.val s.2.val) (fun s => U s.1.1)) :
    Paid F a (fun i => rectangle (n i) (m i) (f i)) T := by
  let V₀ := fun i => ((m i:ℝ)+1)*U i
  have hv : Budget V₀ := fun i =>
    one_le_mul_of_one_le_of_one_le (by simp) (hu i)
  apply Paid.tabulate (f:=fun i j => tab 0 (m i) (f i j)) ht hv 1
    (by simpa using le) w ((Fixed.lit (0:F)).empty.paid a ht)
  have y : Budget (fun s : Tick n => V₀ s.1) := fun s => hv _
  obtain ⟨g,fg,eq⟩ := t
  refine Paid.tabulate (n:=fun q : Tick n => m q.1)
    (f:=fun q => f q.1 q.2.val) y (fun q => hu q.1) 1 ?_
    ((Fixed.left.seq fg).paid _ y |>.congr (fun q => eq q.1))
    ((Fixed.lit (0:F)).paid _ y) body
  intro s
  simp only [Nat.cast_one,one_mul,V₀]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (hu _))


end NR15.Shuttle
