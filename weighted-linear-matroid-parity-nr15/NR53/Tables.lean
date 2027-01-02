import NR53.SumCode
import NR53.GridCost

/-! Families of scalar scans, with a common bound on the dimensions. -/
set_option autoImplicit false
namespace NR53
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Fixed.tableMax {n m : X → ℕ} {g : (X × ℕ) × ℕ → Bool}
    {w : (X × ℕ) × ℕ → ℤ}
    (hn : Fixed F n) (hm : Fixed F m) (hg : Fixed F g) (hw : Fixed F w)
    (a : I → X) (h : Budget T)
    (le : ∀ i, (n (a i):ℝ)*((m (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => tab 0 (n (a i)) (fun j =>
      largest (fun k => g ((a i,j),k)) (fun k => w ((a i,j),k)) (m (a i)))) T := by
  let U := fun i => ((m (a i):ℝ)+1)
  have u : Budget U := by intro i; unfold U; simp
  apply Paid.tabulate (n := fun i => n (a i))
    (f := fun i j => largest (fun k => g ((a i,j),k))
      (fun k => w ((a i,j),k)) (m (a i)))
    h u 1 (by simpa using le) (hn.paid a h) ((Fixed.num 0).paid a h)
  exact Fixed.argmax (Fixed.left.seq hm) hg hw (fun j : Tick (fun i => n (a i)) =>
    (a j.1,j.2.val)) (fun j => u j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

structure Square (n : I → ℕ) (T : I → ℝ) : Prop where
  pos : ∀ i, 0 < n i
  area : ∀ i, (n i:ℝ)*n i ≤ T i

namespace Square
variable {n : I → ℕ} (q : Square n T)
include q

theorem line (i : I) {a : ℕ} (l : a ≤ n i) : (a:ℝ) ≤ T i := by
  have p := Budget.of_nat q.pos i
  exact le_trans (Nat.cast_le.mpr l)
    ((le_mul_of_one_le_right (by positivity) p).trans (q.area i))

theorem budget : Budget T := fun i => by
  simpa using q.line i (show 1 ≤ n i from q.pos i)

theorem rect (i : I) {a b : ℕ} (l : a ≤ n i) (h : b < n i) :
    (a:ℝ)*((b:ℝ)+1) ≤ T i := by
  have b1 : (b:ℝ)+1 ≤ n i := by exact_mod_cast h
  exact (mul_le_mul (Nat.cast_le.mpr l) b1 (by positivity) (by positivity)).trans (q.area i)

theorem grid (i : I) {a b : ℕ} (l : a ≤ n i) (h : b ≤ n i) :
    (a:ℝ) ≤ T i ∧ (b:ℝ) ≤ T i ∧ (a:ℝ)*b ≤ T i :=
  ⟨q.line _ l,q.line _ h,(mul_le_mul (Nat.cast_le.mpr l) (Nat.cast_le.mpr h)
    (by positivity) (by positivity)).trans (q.area i)⟩

end Square
end NR53
