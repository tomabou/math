import NR53.LabelCode

/-! A linear sum and a rectangular family of such sums. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

def totalN (n : ℕ) (f : ℕ → ℕ) := ∑ i : Fin n, f i.val

theorem totalN_scan (n) (f : ℕ → ℕ) :
    scan 0 (fun i a => a + f i) n = totalN n f := by
  unfold totalN
  rw [Fin.sum_univ_eq_sum_range f]
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

theorem Fixed.sumN {n : X → ℕ} {f : X × ℕ → ℕ}
    (hn : Fixed F n) (hf : Fixed F f) (a : I → X)
    (h : Budget T) (le : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => totalN (n (a i)) (fun j => f (a i,j))) T := by
  have w := Fixed.var (F := F) (X := (X × ℕ) × ℕ)
  exact (hn.payScan (.num 0) (w.snd.inc (w.fst.seq hf)) a h le).congr
    (fun i => totalN_scan (n (a i)) (fun j => f (a i,j)))

theorem Fixed.tableSum {n m : X → ℕ} {f : (X × ℕ) × ℕ → ℕ}
    (hn : Fixed F n) (hm : Fixed F m) (hf : Fixed F f)
    (a : I → X) (h : Budget T)
    (le : ∀ i, (n (a i):ℝ)*((m (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => tab 0 (n (a i)) (fun j =>
      totalN (m (a i)) (fun k => f ((a i,j),k)))) T := by
  let U := fun i => ((m (a i):ℝ)+1)
  have u : Budget U := by intro i; unfold U; simp
  apply Paid.tabulate (n := fun i => n (a i))
    (f := fun i j => totalN (m (a i)) (fun k => f ((a i,j),k)))
    h u 1 (by simpa using le) (hn.paid a h) ((Fixed.num 0).paid a h)
  exact Fixed.sumN (Fixed.left.seq hm) hf (fun j : Tick (fun i => n (a i)) =>
    (a j.1,j.2.val)) (fun j => u j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53
