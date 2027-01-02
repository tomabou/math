import NR15.Tier.WireGrid
import NR15.Run.Compile

/-! Time bound for the rectangular solve and three rectangular products. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.GridOp
open NR53 NR53.Phys NR53.Skew
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}

def bill (δ : ℝ) (p : Packet F) := wideTime (9/4+δ) (k p) (k p + n p)

theorem grid {m t u v : ℕ} {T : ℝ} (pos : 0 < m) (p : 0 < t)
    (le : (m:ℝ)*t ≤ T) (a : u ≤ m) (b : v ≤ t) :
    (u:ℝ) ≤ T ∧ (v:ℝ) ≤ T ∧ (u:ℝ)*v ≤ T := by
  have l : (1:ℝ) ≤ m := by exact_mod_cast pos
  have h : (1:ℝ) ≤ t := by exact_mod_cast p
  exact ⟨(Nat.cast_le.mpr a).trans ((le_mul_of_one_le_right (by positivity) h).trans le),
    (Nat.cast_le.mpr b).trans ((le_mul_of_one_le_left (by positivity) l).trans le),
    (mul_le_mul (Nat.cast_le.mpr a) (Nat.cast_le.mpr b) (by positivity) (by positivity)).trans le⟩

variable {I : Type*} (x : I → Packet F) (p : ∀ i, 0 < h (x i)) (s : 0 < δ)

include p s
theorem cost : Paid F x (fun i => result (x i)) (fun i => bill δ (x i)) := by
  let T := fun i => bill δ (x i)
  have pk (i) : 0 < k (x i) := (p i).trans_le (Nat.le_add_left _ _)
  have ge (i) := wide_cover (t:=k (x i)+n (x i)) (pk i) (show 2 ≤ 9/4+δ by linarith)
  have b : Budget T := ((Budget.of_nat pk).mul
    (Budget.of_nat (fun i => (pk i).trans_le (Nat.le_add_right _ (n (x i)))))).grow ge
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have ks : Paid F x (fun i => k (x i)) T :=
    a.fst.thenFixed (Fixed.left.inc Fixed.right.fst) b
  have ts := (ks.pair a.fst.snd.snd).thenFixed (Fixed.left.inc Fixed.right) b
  have w (Y Z : I → Grid F) (u : Paid F x Y T) (v : Paid F x Z T) :
      Paid F x (fun i => prod (k (x i)) (h (x i)) (n (x i)) (Y i) (Z i)) T :=
    (((ks.pair a.fst.snd.fst).pair (u.pair v)).pair ts).seq
      ((square_product F δ s).wide (by linarith)
        (fun i => ((k (x i),h (x i)),Y i,Z i)) (fun i => k (x i) + n (x i))
        pk (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_left ..)
        (fun _ => Nat.le_add_left ..))
  have t : Paid F x (fun i => Q (x i)) T := by
    have z := Normalize.paid s (fun i => h (x i)) (fun i => n (x i))
      (fun i => G (x i)) (fun i => N (x i)) p
    apply (a.fst.snd.pair (a.snd.fst.pair a.snd.snd.fst)).seq
    apply z.snd.mono
    intro i
    have u : h (x i) ≤ k (x i) := Nat.le_add_left _ _
    unfold T bill Normalize.budget wideTime
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr u) (by linarith))
      (Nat.cast_le.mpr (Nat.add_le_add_right u _)) (by positivity) (by positivity)
  have flip_cost (Y : I → Grid F) (y : Paid F x Y T) :
      Paid F x (fun i => flip (r (x i)) (h (x i)) (Y i)) T := by
    apply ((a.fst.fst.pair a.fst.snd.fst).pair y).seq
    exact Fixed.payRect Fixed.left.fst Fixed.left.snd
      (show Fixed F (fun x : (((ℕ × ℕ) × Grid F) × ℕ) × ℕ => x.1.1.2 x.2 x.1.2) by circuit)
      _ b (fun i => grid (pk i) ((pk i).trans_le (Nat.le_add_right _ _)) (ge i)
        (Nat.le_add_right ..) ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
  have l := a.snd.snd.snd.fst
  have m : Paid F x (fun i => mixed (x i)) T := by
    have v := w _ _ a.snd.snd.snd.snd.fst t
    apply (a.fst.snd.pair (l.pair v)).seq
    exact Fixed.payRect Fixed.left.fst Fixed.left.snd
      (show Fixed F (fun x : (((ℕ × ℕ) × Grid F × Grid F) × ℕ) × ℕ =>
        x.1.1.2.1 x.1.2 x.2 + x.1.1.2.2 x.1.2 x.2) by circuit) _ b
        (fun i => grid (pk i) ((pk i).trans_le (Nat.le_add_right _ _)) (ge i)
          (Nat.le_add_left ..) (Nat.le_add_left ..))
  have left := w _ _ (flip_cost _ l) t
  have last := w _ _ (flip_cost _ t) m
  apply t.pair
  apply ((a.fst.fst.pair a.fst.snd.snd).pair (a.snd.snd.snd.snd.snd.pair (left.pair last))).seq
  exact Fixed.payRect Fixed.left.fst Fixed.left.snd
    (show Fixed F (fun x : (((ℕ × ℕ) × Grid F × Grid F × Grid F) × ℕ) × ℕ =>
      x.1.1.2.1 x.1.2 x.2 - x.1.1.2.2.1 x.1.2 x.2 + x.1.1.2.2.2 x.1.2 x.2) by circuit)
    _ b (fun i => grid (pk i) ((pk i).trans_le (Nat.le_add_right _ _)) (ge i)
      (Nat.le_add_right ..) (Nat.le_add_left ..))

end NR15.Tier.Wire.GridOp
