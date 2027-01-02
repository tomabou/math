import NR15.Tier.StudyPull

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Pull
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level Wire.Reader
variable {F : Type} [Field F] [DecidableEq F]

def charge (x : Task F) := wideTime (5/2) (h x) (h x + (n x + 1))

set_option maxHeartbeats 1200000
theorem fixed_sys : Fixed F (fun x : (Task F × ℕ) × ℕ =>
    (if x.1.2 = x.2 then (1:F) else 0) +
      if flag x.1.1 x.1.2 then col x.1.1 (pivot x.1.1 x.1.2) x.2 else 0) := by
  unfold flag
  simp only [ite_and]
  circuit

theorem fixed_rhs : Fixed F (fun x : (Task F × ℕ) × ℕ =>
    if flag x.1.1 x.1.2 then x.1.1.2 (pivot x.1.1 x.1.2) else 0) := by
  unfold flag
  simp only [ite_and]
  circuit

theorem fixed_col : Fixed F (fun x : (Task F × ℕ) × ℕ => col x.1.1 x.2 x.1.2) := by circuit

theorem fixed_h : Fixed F (@h F) := by circuit
theorem fixed_n : Fixed F (@n F) := by circuit

variable {I : Type*} (x : I → Task F) (p : ∀ i, 0 < h (x i))
include p

theorem pay : Paid F x (fun i => external (x i)) (fun i => charge (x i)) := by
  let T := fun i => charge (x i)
  have ge (i) := wide_cover (t:=h (x i)+(n (x i)+1)) (p i) (show (2:ℝ) ≤ 5/2 by norm_num)
  have b : Budget T := ((Budget.of_nat p).mul (Budget.of_nat
    (fun i => (p i).trans_le (Nat.le_add_right _ (n (x i)+1))))).grow ge
  have small (i) {v : ℕ} := Wire.GridOp.grid (v:=v) (p i) ((p i).trans_le (Nat.le_add_right _ _)) (ge i) (le_refl _)
  have hh (i) := small i (Nat.le_add_right (h (x i)) (n (x i)+1))
  have hn (i) := small i ((Nat.le_succ (n (x i))).trans (Nat.le_add_left ..))
  have ho (i) := small i ((Nat.succ_pos (n (x i))).trans_le (Nat.le_add_left ..))
  have u := Fixed.payRect fixed_h fixed_h fixed_sys x b hh
  have v := Fixed.payRect fixed_h (.num 1) fixed_rhs x b ho
  have g := Fixed.payRect fixed_h fixed_n fixed_col x b hn
  have a := fixed_h.paid x b
  have z : Paid F x (fun i => sol (x i)) T := by
    apply ((a.pair ((Fixed.num 1).paid x b)).pair (u.pair v)).seq
    apply (Normalize.paid (by norm_num : (0:ℝ) < 1/4)
      (fun i => h (x i)) (fun _ => 1) (fun i => sys (x i)) (fun i => rhs (x i)) p).snd.mono
    intro i
    unfold T charge Normalize.budget
    rw [show (9/4+1/4:ℝ) = 5/2 by norm_num]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.add_le_add_left (Nat.succ_pos _) _)) (by positivity)
  have l := (a.pair z).seq (Fixed.payRect Fixed.left Fixed.left
    (show Fixed F (fun y : ((ℕ × Grid F) × ℕ) × ℕ => y.1.1.2 y.2 0) by circuit)
    _ b hh)
  have t := (a.pair (fixed_n.paid x b)).thenFixed (Fixed.left.inc Fixed.right) b
  have w : Paid F x (fun i => update (x i)) T := by
    apply (((a.pair a).pair (l.pair g)).pair t).seq
    apply ((square_product F (1/4) (by norm_num)).wide (by norm_num)
      (fun i => ((h (x i),h (x i)),left (x i),right (x i))) (fun i => h (x i) + n (x i))
      p (fun _ => Nat.le_add_right ..) (fun _ => le_rfl) (fun _ => le_rfl)).mono
    intro i
    unfold T charge
    rw [show (9/4+1/4:ℝ) = 5/2 by norm_num]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.add_le_add_left (Nat.le_succ _) _)) (by positivity)
  apply (Paid.input.pair w).seq
  exact Fixed.payTab (Fixed.left.seq fixed_n) (.lit 0)
    (show Fixed F (fun y : (Task F × Grid F) × ℕ => y.1.1.2 y.2 - y.1.2 0 y.2) by circuit)
    _ b (fun i => (hn i).2.1)

end NR15.Tier.Study.Pull
