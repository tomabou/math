import NR53.Wide
import NR53.Pivots

/-! Compiling a half-block update, including gathering the pivot columns,
the paid product and the final entrywise subtraction. -/
set_option autoImplicit false
namespace NR53.Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev Dims := ℕ × ℕ × ℕ
abbrev Args (F : Type) := Dims × Grid F

theorem wide_budget {n t : I → ℕ} (hn : ∀ i, 0 < n i)
    (ht : ∀ i, n i ≤ t i) (hs : 2 ≤ s) :
    Budget (fun i => wideTime s (n i) (t i)) :=
  ((Budget.of_nat hn).mul (Budget.of_nat (n := t) (fun i => (hn i).trans_le (ht i)))).grow
    (fun i => wide_cover (hn i) hs)

theorem wide_box {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) (hs : 2 ≤ s) :
    (n : ℝ) ≤ wideTime s n t ∧ (t : ℝ) ≤ wideTime s n t ∧
    (n : ℝ) * t ≤ wideTime s n t :=
  box_le hn (hn.trans_le ht) le_rfl le_rfl (wide_cover hn hs)

theorem wide_mono {n m t : ℕ} (hn : n ≤ m) (hs : 2 ≤ s) :
    wideTime s n t ≤ wideTime s m t :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn)
    (by linarith)) (by positivity)

theorem wide_small {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) (hs : 2 ≤ s) :
    (n : ℝ) ≤ wideTime s n t ∧ (n : ℝ) ≤ wideTime s n t ∧
    (n : ℝ) * n ≤ wideTime s n t :=
  box_le hn (hn.trans_le ht) le_rfl ht (wide_cover hn hs)

theorem paid_reduce (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s)
    (n w t : I → ℕ) (X : I → Grid F) (A : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ t i) :
    Paid F (fun i => (((n i,w i,t i),X i),A i))
      (fun i => reduce (n i) (w i) (t i) (X i) (A i))
      (fun i => wideTime s (n i) (t i)) := by
  let a := fun i => (((n i,w i,t i),X i),A i)
  let T := fun i => wideTime s (n i) (t i)
  have budget := wide_budget hn ht hs
  have z := Fixed.var (F := F) (X := Args F × Table F)
  have u := Fixed.var (F := F) (X := ((Args F × Table F) × ℕ) × ℕ)
  have y := u.fst.fst
  have col := y.snd.fst.get u.snd
  have cell := Fixed.by_test (col.lt y.fst.fst.snd.fst)
    ((y.fst.snd.get u.fst.snd).get col) (Fixed.lit 0)
  have m := z.fst.fst.fst
  have get := Fixed.payRect m m cell a budget
    (fun i => wide_small (hn i) (ht i) hs)
  let job := fun i => ((n i,n i),coeff (n i) (w i) (X i) (A i),(A i).2)
  have src := Paid.input (F := F) (a := a) (T := T)
  have size := src.fst.fst.fst
  have pre : Paid F a (fun i => (job i,t i)) T :=
    ((size.pair size).pair (get.pair src.snd.snd)).pair src.fst.fst.snd.snd
  have prod := pre.seq (P.wide hs job t hn ht (fun _ => le_rfl) (fun _ => le_rfl))
  have v := Fixed.var (F := F) (X := Args F × Grid F)
  have r := Fixed.var (F := F) (X := ((Args F × Grid F) × ℕ) × ℕ)
  have x := r.fst.fst
  have diff := ((x.fst.snd.get r.fst.snd).get r.snd).sub ((x.snd.get r.fst.snd).get r.snd)
  apply ((src.fst.pair prod).seq (Fixed.payRect v.fst.fst.fst v.fst.fst.snd.snd diff _
    budget (fun i => wide_box (hn i) (ht i) hs))).congr
  intro i
  apply rectangle_congr
  intro j k hj hk
  dsimp only [a] at hj hk ⊢
  simp only [wide,job,rectangle_in _ hj hk]

end NR53.Elim
