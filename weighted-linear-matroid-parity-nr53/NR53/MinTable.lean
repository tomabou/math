import NR53.Earliest
import NR53.Tables

/-! One minimum with a prescribed cap for each row of a rectangle. -/
set_option autoImplicit false
namespace NR53
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Fixed.minTable {n m : X → ℕ} {q : X × ℕ → ℕ} {f : (X × ℕ) × ℕ → ℕ}
    (hn : Fixed F n) (hm : Fixed F m) (hq : Fixed F q) (hf : Fixed F f)
    (a : I → X) (h : Budget T)
    (le : ∀ i, (n (a i):ℝ)*((m (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => tab 0 (n (a i)) (fun j =>
      leastTime (q (a i,j)) (m (a i)) (fun k => f ((a i,j),k)))) T := by
  let U := fun i => (m (a i):ℝ)+1
  have v : Budget U := by intro i; unfold U; simp
  apply Paid.tabulate (n := fun i => n (a i))
    (f := fun i j => leastTime (q (a i,j)) (m (a i)) (fun k => f ((a i,j),k)))
    h v 1 (by simpa using le) (hn.paid a h) ((Fixed.num 0).paid a h)
  exact hq.minimum (Fixed.left.seq hm) hf
    (fun j : Tick (fun i => n (a i)) => (a j.1,j.2.val))
    (fun j => v j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53
