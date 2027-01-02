import NR53.Setup
import NR53.CompressCode

/-! W.1: the input and cost arrays are built by explicitly charged loops. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev WithMax (F : Type) := Input F × ℤ

theorem fixed_twinCell : Fixed F (fun y : (WithMax F × ℕ) × ℕ =>
    twinCell y.1.1.1.rows y.1.1.1.pairs y.1.1.1.2.1 y.1.2 y.2) := by
  have y := Fixed.var (F := F) (X := (WithMax F × ℕ) × ℕ)
  have i := y.fst.snd
  have j := y.snd
  have x := y.fst.fst.fst
  have r := x.fst.fst
  have p := x.fst.snd
  have g := x.snd.fst
  have a := (Fixed.num 2).times p
  have b := (Fixed.num 4).times p
  have top := i.lt r
  have l := Fixed.by_test top ((g.get i).get j) (Fixed.lit 0)
  have k := Fixed.by_test top (Fixed.lit 0) ((g.get (i.dec r)).get (j.dec a))
  have u := b.inc ((Fixed.num 2).times i)
  have v := (b.inc ((Fixed.num 2).times (i.dec r))).inc (.num 1)
  have e := Fixed.by_test top
    (Fixed.by_test (j.eq u) (.lit 1) (.lit 0))
    (Fixed.by_test (j.eq v) (.lit 1) (.lit 0))
  exact Fixed.by_test (j.lt a) l (Fixed.by_test (j.lt b) k e)

theorem fixed_priceCell : Fixed F (fun y : WithMax F × ℕ =>
    priceCell y.1.1.rows y.1.1.pairs y.1.1.2.2 y.1.2 y.2) := by
  have y := Fixed.var (F := F) (X := WithMax F × ℕ)
  have x := y.fst.fst
  have p := x.fst.snd
  have W := y.fst.snd
  have j := y.snd
  have idx := Fixed.by_test (j.lt p) j (j.dec p)
  have c := Fixed.by_test (j.lt (p.inc p)) (W.minus (x.snd.snd.get idx)) W
  exact (x.fst.fst.inc (.num 1)).scale c

theorem paid_prepare (x : I → Input F) (W : I → ℤ) (hr : ∀ i, 0 < (x i).rows)
    (hp : ∀ i, 0 < (x i).pairs) :
    Paid F (fun i => (x i,W i))
      (fun i => prepare (x i).rows (x i).pairs (x i).2.1 (x i).2.2 (W i))
      (fun i => (((x i).rows+(x i).rows:ℕ):ℝ) *
        ((2*((x i).pairs+(x i).pairs+(x i).rows):ℕ):ℝ)) := by
  let a := fun i => (x i,W i)
  let n := fun i => (x i).rows+(x i).rows
  let m := fun i => 2*((x i).pairs+(x i).pairs+(x i).rows)
  have hn : ∀ i, 0 < n i := fun i => Nat.add_pos_left (hr i) _
  have hm : ∀ i, 0 < m i := by intro i; unfold m; have := hp i; omega
  have h := (Budget.of_nat hn).mul (Budget.of_nat hm)
  have box := fun i => box_le (hn i) (hm i) le_rfl le_rfl le_rfl
  have z := Fixed.var (F := F) (X := WithMax F)
  have r := z.fst.fst.fst
  have p := z.fst.fst.snd
  have b := (p.inc p).inc r
  have v := (Fixed.num 2).times b
  have sz := r.inc r
  have matrix := Fixed.payRect sz v fixed_twinCell a h box
  have price := Fixed.payTab b (Fixed.int 0) fixed_priceCell a h
    (fun i => (Nat.cast_le.mpr (by dsimp only [a,m,Input.pairs,Input.rows]; omega)).trans (box i).2.1)
  exact ((sz.pair b).paid a h).pair (matrix.pair price)

theorem paid_setup (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Input F) (hr : ∀ i, 0 < (x i).rows) (hp : ∀ i, 0 < (x i).pairs) :
    Paid F x (fun i => setup (x i))
      (fun i => wideTime s (x i).rows (2*(x i).pairs)) := by
  let n := fun i => 2*(x i).pairs
  let T := fun i => wideTime s (x i).rows (n i)
  let y : I → Input F := fun i =>
    ((height (x i),(x i).pairs),capped (x i),(x i).2.2)
  have hn : ∀ i, 0 < n i := by intro i; unfold n; have := hp i; omega
  have h : Budget T := ((Budget.of_nat hr).mul (Budget.of_nat hn)).grow
    (fun i => wide_cover (hr i) hs.le)
  have src := Paid.input (F := F) (a := x) (T := T)
  have u := Fixed.var (F := F) (X := Input F)
  have len := (Fixed.num 2).times u.fst.snd
  have r := u.fst.fst
  have cap := Fixed.by_test (r.lt len) r len
  have sm : Paid F x (fun i => height (x i)) T :=
    (cap.paid x h).congr (fun i => by
      unfold height Input.pairs Input.rows; split <;> omega)
  have q := ((src.fst.fst.pair (len.paid x h)).pair src.snd.fst).seq
    (paid_compress P hs (fun i => (x i).rows) n (fun i => (x i).2.1) hr hn)
  have g : Paid F x y T := (sm.pair src.fst.snd).pair (q.pair src.snd.snd)
  have H : Paid F x (fun i => (high (x i):ℤ)) T := paid_high x h (by
    intro i
    exact (Nat.cast_le.mpr (by unfold n; omega : (x i).pairs ≤ n i)).trans
      (box_le (hr i) (hn i) le_rfl le_rfl (wide_cover (hr i) hs.le)).2.1)
  have hy : ∀ i, 0 < (y i).rows := fun i => lt_min (hr i) (hn i)
  apply (g.pair H).seq
  apply (paid_prepare y (fun i => (high (x i):ℤ)) hy hp).grow 8
  intro i
  have a := min_le_left (x i).rows (n i)
  have b := min_le_right (x i).rows (n i)
  have e : (y i).rows = min (x i).rows (n i) := rfl
  have w : (y i).pairs = (x i).pairs := rfl
  have h₁ : (y i).rows+(y i).rows ≤ 2*(x i).rows := by omega
  have h₂ : 2*((y i).pairs+(y i).pairs+(y i).rows) ≤ 4*n i := by
    unfold n at *; omega
  calc
    _ ≤ ((2*(x i).rows:ℕ):ℝ)*((4*n i:ℕ):ℝ) :=
      mul_le_mul (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂) (by positivity) (by positivity)
    _ = (8:ℕ)*((x i).rows:ℝ)*n i := by push_cast; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wide_cover (hr i) hs.le) (by positivity)

end NR53
