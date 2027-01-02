import NR53.Argmax
import NR15.Flag.MergeSort

/-! Evaluation of a single pass using only integer comparisons and
array accesses. Empty blocks at the end of a pass are permitted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


abbrev Row := (ℕ × ℕ) × Mem ℤ × Mem ℕ
abbrev Iter := (Row × ℕ) × Mem ℕ

def first (z : Iter) := start z.1.1.1.1 (2*z.1.1.1.2) z.1.2
def middle (z : Iter) := start z.1.1.1.1 z.1.1.1.2 (2*z.1.2+1)
def last (z : Iter) := start z.1.1.1.1 (2*z.1.1.1.2) (z.1.2+1)
def walkAt (z : Iter) :=
  walk z.1.1.2.1 z.1.1.2.2 (first z) (middle z) (last z) z.2 (last z - first z)

theorem paid_walk {x : ι → Iter} (b : Budget T)
    (w : ∀ i, (2:ℝ)*(x i).1.1.1.2 ≤ T i) :
    Paid F x (walkAt ∘ x) T := by
  let f := fun z : Iter => last z - first z
  let base := fun z : Iter => ((first z,middle z),z.2)
  let move := fun z : (Iter × ℕ) × State =>
    step z.1.1.1.1.2.1 z.1.1.1.1.2.2 (first z.1.1) (middle z.1.1) (last z.1.1) z.1.2 z.2
  refine (show Fixed F f by unfold f; circuit).payScan
    (show Fixed F base by unfold base; circuit) (show Fixed F move by unfold move; circuit)
    x b ?_
  intro i
  refine le_trans ?_ (w i)
  rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← Nat.cast_mul]
  exact Nat.cast_le.mpr length

theorem count_le : count n w * (2*w) ≤ n+2*w := by
  rw [count,Nat.succ_mul,mul_comm (n/(2*w))]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem paid_pass {x : ι → Row} (b : Budget T)
    (u : ∀ i, 0 < (x i).1.2)
    (w : ∀ i, (((x i).1.1 + 2*(x i).1.2 : ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => pass (x i).2.1 (x i).2.2 (x i).1.1 (x i).1.2) T := by
  let n := fun i => count (x i).1.1 (x i).1.2
  let U := fun i => ((2*(x i).1.2:ℕ):ℝ)
  have h : Budget U := fun i => Nat.one_le_cast.mpr (Nat.mul_pos (by decide) (u i))
  let z := fun i => through (x i).2.1 (x i).2.2 (x i).1.1 (x i).1.2
  refine Paid.loop (n:=n) (s:=z) b h 1 ?_
    ((show Fixed F (fun y : Row => count y.1.1 y.1.2) by circuit).paid x b)
    ((Fixed.num 0).empty.paid x b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact (show (n i:ℝ) * U i ≤
      (((x i).1.1 + 2*(x i).1.2 : ℕ):ℝ) by
        rw [show U i = ((2*(x i).1.2:ℕ):ℝ) from rfl,← Nat.cast_mul]
        exact Nat.cast_le.mpr count_le).trans (w i)
  exact (paid_walk (x:=fun j : Tick n => ((x j.1,j.2.val),z j.1 j.2.val))
    (fun j => h _) (fun j => by simp [U])).snd

end NR15.Flag.Merge
