import NR53.ReduceCode
import Mathlib.Data.Nat.Sqrt

/-! Integer rounding for thin products. One linear scan, charged only
once in a product. No square root primitive is used. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*}

def roof (n : ℕ) := Nat.sqrt (n-1)+1

theorem roof_pos (n : ℕ) : 0 < roof n := Nat.succ_pos _

theorem roof_le {n : ℕ} (h : 0 < n) : roof n ≤ n := by
  have := Nat.sqrt_le_self (n-1)
  unfold roof; omega

theorem roof_thin {n : ℕ} (h : 0 < n) : Thin n (roof n) := by
  unfold Thin roof
  rw [Nat.add_sub_cancel,pow_two]
  have := Nat.sqrt_le (n-1)
  omega

theorem roof_sq (n : ℕ) : n ≤ roof n * roof n := by
  have : n-1 < roof n * roof n := Nat.lt_succ_sqrt (n-1)
  omega

theorem roof_scan (n : ℕ) (h : 0 < n) :
    scan 1 (fun i k => if (i+1)*(i+1) < n then (i+1)+1 else k) n = roof n := by
  let f := fun i k : ℕ => if (i+1)*(i+1) < n then (i+1)+1 else k
  have e (m : ℕ) : scan 1 f m = min m (Nat.sqrt (n-1))+1 := by
    induction m with
    | zero => simp [scan]
    | succ m ih =>
      rw [scan,ih]
      have u : (m+1)*(m+1) < n ↔ m+1 ≤ Nat.sqrt (n-1) := by
        rw [Nat.le_sqrt]; omega
      unfold f
      split <;> omega
  rw [e,min_eq_right ((Nat.sqrt_le_self _).trans (Nat.sub_le _ 1))]
  rfl

theorem paid_roof (F : Type) [Field F] [DecidableEq F] (n : I → ℕ)
    {T : I → ℝ} (h : Budget T) (hn : ∀ i, 0 < n i) (le : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F n (fun i => roof (n i)) T := by
  let s := fun l => scan 1 (fun i k => if (i+1)*(i+1) < n l then (i+1)+1 else k)
  apply Paid.congr (b := fun i => s i (n i)) _ (fun i => roof_scan _ (hn i))
  apply Paid.loop (s := s) h (U := fun _ => 1) (fun _ => le_rfl) 1 (by simpa using le)
    Paid.input ((Fixed.num 1).paid _ h)
  have u := Fixed.var (F := F) (X := (ℕ × ℕ) × ℕ)
  have k := u.fst.snd.inc (.num 1)
  exact (Fixed.by_test ((k.times k).lt u.fst.fst) (k.inc (.num 1)) u.snd).paid _
    (fun _ => le_rfl)

theorem roof_count {n : ℕ} (hn : 0 < n) (b : ℕ) :
    ((b/roof n+1:ℕ):ℝ) ≤ 1 + b / Real.sqrt n := by
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have h : Real.sqrt n ≤ (roof n:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [pow_two]; exact_mod_cast roof_sq n
  apply add_le_add le_rfl
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos p)).mpr
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
    (by exact_mod_cast Nat.div_mul_le_self b (roof n))

end NR53
