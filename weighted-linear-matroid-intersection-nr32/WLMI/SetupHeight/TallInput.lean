import WLMI.Height.Binary
import WLMI.PivotBits.Tall
import WLMI.History.Polynomial
import WLMI.BodyHeight.Prior

/-!
# Input size at the call to the square solver

The program for tall inputs replaces the two matrices with square
summaries. A single rank-profile bound applies to any list of blocks
already processed. The total binary input passed to the next solver
is at most 24 times the cube of the original size, including the two
reduced matrices, all unchanged weights and the new dimensions.
-/
noncomputable section
namespace WLMI.TallBits
open History Height WeightBits Tall Gauss
variable {r n b a s : ℕ}

theorem length_entries (A : Tab ℚ r n) : (enumerate A).length = r*n := by
  rw [enumerate,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp

theorem entries_of_mem {A : Tab ℚ r n} {z : ℚ} (hz : z ∈ enumerate A) :
    ∃ (i : Fin r) (j : Fin n), A i j = z := by
  obtain ⟨y,hy,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hz
  exact ⟨i,j,hj⟩

theorem bits_between {z : ℚ} (h : WeightBits.Height z b) :
    2 ≤ bits z ∧ bits z ≤ 2*b+2 := by
  have h₁ := (Nat.log_mono_right (b:=2) h.1).trans_eq (Nat.log_pow (by decide) b)
  have h₂ := (Nat.log_mono_right (b:=2) h.2).trans_eq (Nat.log_pow (by decide) b)
  unfold bits
  simp only [Nat.log2_eq_log_two]
  omega

private theorem sum_lower (xs : List ℚ) :
    2 * xs.length ≤ (xs.map bits).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have := (bits_between (height_bits z)).1
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem sum_upper {xs : List ℚ}
    (h : ∀ z ∈ xs, WeightBits.Height z b) :
    (xs.map bits).sum ≤ xs.length * (2*b+2) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have hz := (bits_between (h z List.mem_cons_self)).2
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,add_comm (xs.length * (2*b+2))]
    exact Nat.add_le_add hz hs

theorem matrix_lower (A B : Tab ℚ r n) : 4*(r*n) ≤ matrixBits A B := by
  have h := sum_lower (enumerate A ++ enumerate B)
  rw [List.length_append,length_entries,length_entries] at h
  unfold matrixBits
  omega

theorem matrix_upper {A B : Tab ℚ r n}
    (hA : Table rational (Matrix.of A) b) (hB : Table rational (Matrix.of B) b) :
    matrixBits A B ≤ 2*(r*n)*(2*b+2) := by
  have hh : ∀ z ∈ (enumerate A ++ enumerate B), WeightBits.Height z b := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨i,j,rfl⟩ := entries_of_mem hz
      exact ((rational_table _).mp hA).reduced i j
    · obtain ⟨i,j,rfl⟩ := entries_of_mem hz
      exact ((rational_table _).mp hB).reduced i j
  have h := sum_upper hh
  rw [List.length_append,length_entries,length_entries,← two_mul] at h
  exact h

theorem size_estimate (h : r+n+1 ≤ s) (hb : b ≤ s) :
    PivotBits.budget rational (4*(r+n+1)) b + b + rational.loss + blocks r n * n ≤
      22*s^2 := by
  have hb' : blocks r n * n ≤ s := by
    unfold blocks
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self r n
    omega
  have hs : s ≤ s^2 := Nat.le_self_pow (by decide) s
  change 4*(r+n+1)*(b+0+4*(r+n+1)) + b + 0 + blocks r n * n ≤ _
  calc
    _ ≤ 4*s*(s+0+4*s) + s + 0 + s := by gcongr
    _ ≤ 22*s^2 := by ring_nf; omega

/-- This includes every partial fold and permits arbitrary block order. -/
theorem prefix_height (E : Rect ℚ (n+n) n a) {A : Tab ℚ r n}
    (hA : Table rational (Matrix.of A) b) (h : r+n+1 ≤ s) (hb : b ≤ s)
    (xs : List (Fin (blocks r n))) :
    Table rational (Matrix.of (xs.foldr (appendRows E A) 0)) (22*s^2) := by
  have hl := size_estimate h hb
  obtain ⟨d,hd,hs,hu⟩ := PivotBits.tall_prefix E hA xs
  exact ⟨d,hd,rational.mono hl hs,fun i j => rational.mono hl (hu i j)⟩

theorem summary_size (E : Rect ℚ (n+n) n a) (hr : n ≤ r)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    inputBits (summary E A) (summary E B) w ≤ 24*(inputBits A B w)^3 := by
  let s := inputBits A B w
  have hb : matrixBits A B ≤ s := by unfold s inputBits; omega
  have h : r+n+1 ≤ s := by unfold s inputBits; omega
  have hn : 4*(n*n) ≤ s := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hr)).trans
    ((matrix_lower A B).trans hb)
  obtain ⟨hA,hB⟩ := inputTables (Matrix.of A) (Matrix.of B)
  have hm : matrixBits (summary E A) (summary E B) ≤ 2*(n*n)*(2*(22*s^2)+2) :=
    matrix_upper (prefix_height E hA h hb _) (prefix_height E hB h hb _)
  have hp : 1 ≤ s^2 := Nat.one_le_pow _ _ (by omega)
  have hq : s ≤ s^3 := Nat.le_self_pow (by decide) s
  have ht : matrixBits (summary E A) (summary E B) ≤ 23*s^3 := calc
    _ ≤ 2*(n*n)*(2*(22*s^2)+2) := hm
    _ ≤ 2*(n*n)*(46*s^2) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*(n*n)*(23*s^2) := by ring
    _ ≤ s*(23*s^2) := Nat.mul_le_mul_right _ hn
    _ = 23*s^3 := by ring
  have hw : 1+n+n+weightBits w ≤ s := by unfold s inputBits; omega
  change 1+n+n+matrixBits (summary E A) (summary E B)+weightBits w ≤ 24*s^3
  omega

end WLMI.TallBits
end
