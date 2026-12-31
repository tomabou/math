import NR53.Strip

/-! X.1. Products of shape n × b by b × t, n ≤ t. The materialization
cost includes both the list of blocks and the final dense array.
-/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}
    {shape : ℕ → ℕ → Prop}

noncomputable def wideTime (s : ℝ) (n t : ℕ) := (n:ℝ)^(s-1)*t

theorem wide_cover {n t : ℕ} (hn : 0 < n) (hs : 2 ≤ s) :
    (n:ℝ)*t ≤ wideTime s n t := by
  unfold wideTime
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 ≤ s-1)

theorem wide_cost {n t : ℕ} (hn : 0 < n) (ht : n ≤ t) (_hs : 2 ≤ s) :
    ((t/n+1:ℕ):ℝ) * (n:ℝ)^s ≤ 2 * wideTime s n t := by
  have u : ((t/n+1:ℕ):ℝ) * n ≤ 2 * (t:ℝ) := by
    have : (t/n+1)*n ≤ 2*t := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self t n
      omega
    exact_mod_cast this
  have p : (n:ℝ)^s = n * (n:ℝ)^(s-1) := by
    conv_lhs => rw [show s = 1+(s-1) by ring,Real.rpow_add (by positivity : (0:ℝ) < n),Real.rpow_one]
  unfold wideTime
  rw [p,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)^(s-1))).trans
  exact le_of_eq (by ring)

def wide (x : Job F) (t : ℕ) : Grid F :=
  rectangle x.1.1 t (dot x.2.1 x.2.2 x.1.2)

def tiles (x : Job F) (t : ℕ) :=
  tab (Formula.zeroGrid F) (t/x.1.1+1) (productTile x)

omit [DecidableEq F] in
theorem tiles_eq (x : Job F) (t : ℕ) (hn : 0 < x.1.1) :
    rectangle x.1.1 t (fun i j => tiles x t (j/x.1.1) i (j%x.1.1)) = wide x t := by
  apply rectangle_congr
  intro i j hi hj
  have le : j/x.1.1 < t/x.1.1+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  simp only [tiles,tab_in _ _ le,productTile,rectangle_in _ hi (Nat.mod_lt j hn),
    Nat.mod_add_div]

theorem ProductSpec.wide (P : ProductSpec F s shape) (hs : 2 ≤ s)
    (x : I → Job F) (t : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (hw : ∀ i, (x i).1.1 ≤ t i)
    (hb : ∀ i, (x i).1.2 ≤ (x i).1.1) (hx : ∀ i, shape (x i).1.1 (x i).1.2) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => wideTime s (x i).1.1 (t i)) := by
  let T := fun i => wideTime s (x i).1.1 (t i)
  let U := fun i => ((x i).1.1:ℝ)^s
  let a := fun i => (x i,t i)
  let n := fun i => t i / (x i).1.1 + 1
  have ht : ∀ i, 0 < t i := fun i => lt_of_lt_of_le (hn i) (hw i)
  have B : Budget T := ((Budget.of_nat hn).mul (Budget.of_nat ht)).grow
    (fun i => wide_cover (hn i) hs)
  have D : Budget U := (Budget.of_nat hn).pow (by linarith)
  have z := Fixed.var (F := F) (X := Job F × ℕ)
  have num : Paid F a n T := ((z.snd.quot z.fst.fst.fst).inc (.num 1)).paid a B
  have base : Paid F a (fun _ => Formula.zeroGrid F) T :=
    (Fixed.lit 0).empty.empty.paid a B
  have array : Paid F a (fun i => tiles (x i) (t i)) T := by
    apply Paid.tabulate (f := fun i => productTile (x i)) B D 2
      (fun i => by simpa only [Nat.cast_ofNat] using wide_cost (hn i) (hw i) hs) num base
    have src := Paid.input (F := F) (a := fun j : Tick n => (a j.1,j.2.val))
      (T := fun j => U j.1)
    exact (src.fst.fst.pair src.snd).seq (P.blocks (I := Tick n) hs (fun j => x j.1) (fun j => j.2.val)
      (fun j => hn j.1) (fun j => hb j.1) (fun j => hx j.1))
  have inp := Paid.input (F := F) (a := a) (T := T)
  have arg := (inp.fst.fst.fst.pair inp.snd).pair array
  have v := Fixed.var (F := F) (X := (ℕ × ℕ) × Mem (Grid F))
  have r := Fixed.var (F := F) (X := (((ℕ × ℕ) × Mem (Grid F)) × ℕ) × ℕ)
  have m := r.fst.fst.fst.fst
  have cell := ((r.fst.fst.snd.get (r.snd.quot m)).get r.fst.snd).get (r.snd.rem m)
  exact (arg.seq (Fixed.payRect v.fst.fst v.fst.snd cell _ B (fun i =>
    box_le (hn i) (ht i) le_rfl le_rfl (wide_cover (hn i) hs)))).congr
      (fun i => tiles_eq _ _ (hn i))

end NR53
