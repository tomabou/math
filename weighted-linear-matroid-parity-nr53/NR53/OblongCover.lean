import NR53.Oblong
import NR53.Wide
import NR53.ReduceCode

/-! Recursive product on a growing output width. Each dot product splits along the short dimension. -/
set_option autoImplicit false
namespace NR53.Oblong
section
open Finset Formula
variable {F : Type} [Field F] {q h R : ℕ} (f : Oblong F q h R)

def child (t : Job F × ℕ) : Job F :=
  let n := t.1.1.1 / q
  let b := t.1.1.2 / h
  ((n,b),
    rectangle n n (fun i j =>
      linear (coeff f.left t.2) (fun u => t.1.2.1 (i + n*u.1.val) (j + n*u.2.val))),
    rectangle n b (fun i j =>
      linear (coeff f.right t.2) (fun u => t.1.2.2 (i + n*u.1.val) (j + b*u.2.val))))

def accumulate (t : ((Job F × ℕ) × Grid F) × Grid F) : Grid F :=
  let N := t.1.1.1.1.1
  let n := N / q
  let B := t.1.1.1.1.2
  let b := B / h
  rectangle N B (fun i j => t.1.2 i j +
    t.2 (i%n) (j%b) * f.output t.1.1.2 (i/n) (j/b))

def program : Recipe (Job F) (Grid F) :=
  ⟨R,zeroGrid F,scalar,f.child,f.accumulate⟩

theorem valid_child (hq : 0 < q) (hh : 0 < h) (d : ℕ) (x : Job F)
    (hx : valid q h (d+1) x) (l : ℕ) : valid q h d (f.child (x,l)) :=
  sizes hq hh hx

theorem accumulation (d : ℕ) (x : Job F) (i j : ℕ) (hi : i < x.1.1)
    (hj : j < x.1.2) :
    let n := x.1.1 / q
    let b := x.1.2 / h
    f.program.eval (d+1) x i j =
      ∑ l : Fin R, f.program.eval d (f.child (x,l.val)) (i%n) (j%b) *
        f.output l.val (i/n) (j/b) := by
  let n := x.1.1 / q
  let b := x.1.2 / h
  let step := fun l acc => f.accumulate (((x,l),acc),f.program.eval d (f.child (x,l)))
  have eq (m : ℕ) : scan (zeroGrid F) step m i j =
      ∑ l : Fin m, f.program.eval d (f.child (x,l.val)) (i%n) (j%b) *
        f.output l.val (i/n) (j/b) := by
    induction m with
    | zero => simp [scan,zeroGrid]
    | succ m ih =>
      rw [scan,Fin.sum_univ_castSucc]
      change f.accumulate _ i j = _
      rw [accumulate,rectangle_in _ hi hj]
      exact congrArg₂ (· + ·) ih rfl
  exact eq R

theorem combine_blocks (x : Job F) (n b : ℕ)
    (en : x.1.1 / q = n) (eb : x.1.2 / h = b)
    (i j : ℕ) (hi : i < n) (hj : j < b) (z : Pos q h) :
    (∑ l : Fin R, dot (f.child (x,l.val)).2.1 (f.child (x,l.val)).2.2 n i j *
        f.out l z) =
    dot x.2.1 x.2.2 (q*n) (i+n*z.1.val) (j+b*z.2.val) := by
  rw [dot_split _ _ n]
  simp only [dot,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  let X := fun u : Pos q q => x.2.1 (i+n*u.1.val) (k.val+n*u.2.val)
  let Y := fun u : Pos q h => x.2.2 (k.val+n*u.1.val) (j+b*u.2.val)
  have eq := f.contraction X Y z
  refine Eq.trans (sum_congr rfl ?_) eq
  intro l _
  simp only [child,en,eb,rectangle_in _ hi k.isLt,rectangle_in _ k.isLt hj,
    coeff_fin,X,Y]

/-- The same recursive value used by the cost compiler computes every
entry of the rectangular product. No product is issued at unit cost. -/
theorem correct (hq : 0 < q) (hh : 0 < h) (d : ℕ) (x : Job F) (hx : valid q h d x)
    (i j : ℕ) (hi : i < q^d) (hj : j < h^d) :
    f.program.eval d x i j = dot x.2.1 x.2.2 (q^d) i j := by
  induction d generalizing x i j with
  | zero =>
    have ei : i = 0 := by simpa using hi
    have ej : j = 0 := by simpa using hj
    subst i j
    rw [dot,pow_zero,Fin.sum_univ_one]
    rfl
  | succ d ih =>
    obtain ⟨en,eb⟩ := sizes hq hh hx
    have hn : 0 < q^d := pow_pos hq _
    have hi' := Nat.mod_lt i hn
    have hb : 0 < h^d := pow_pos hh _
    have hj' := Nat.mod_lt j hb
    have ii : i / q^d < q := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← pow_succ'])
    have jj : j / h^d < h := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ'])
    rw [f.accumulation d x i j (by rwa [hx.1]) (by rwa [hx.2]),en,eb,pow_succ' q]
    let z : Pos q h := (⟨i / q^d,ii⟩,⟨j / h^d,jj⟩)
    have eq := f.combine_blocks x (q^d) (h^d) en eb (i%q^d) (j%h^d) hi' hj' z
    dsimp only [z] at eq
    rw [Nat.mod_add_div,Nat.mod_add_div] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro l _
    rw [ih _ (f.valid_child hq hh d x hx _) _ _ hi' hj']
    exact congrArg (fun a => _ * a) (f.output_fin l z.1 z.2)

end

/-! Compiled child preparation and accumulation for wide products. -/
section
open Formula
variable {F : Type} [Field F] [DecidableEq F] {q h R : ℕ} (f : Oblong F q h R)

def childBound (q h C : ℕ) (x : Job F) :=
  C * ((x.1.1 / q)+1) * (((x.1.1 / q)+1)+((x.1.2 / h)+1))

def joinBound (C : ℕ) (x : Job F) := C * (x.1.1+1) * (x.1.2+1)

theorem child_code :
    ∃ C, Computes F f.child (fun t => childBound q h C t.1) := by
  have t := Fixed.var (F := F) (X := Job F × ℕ)
  have n := t.fst.fst.fst.quot (.num q)
  have b := t.fst.fst.snd.quot (.num h)
  obtain ⟨d,hd⟩ := n.pair b
  obtain ⟨a,ha⟩ := linear_array f.left n n t.snd t.fst.snd.fst
  obtain ⟨c,hc⟩ := linear_array f.right n b t.snd t.fst.snd.snd
  refine ⟨d+a+c,(hd.pair (ha.pair hc)).mono ?_⟩
  intro y
  unfold childBound
  ring_nf
  omega

theorem join_code :
    ∃ C, Computes F f.accumulate (fun t => joinBound C t.1.1.1) := by
  let Z := ((Job F × ℕ) × Grid F) × Grid F
  let N := fun x : Z => x.1.1.1.1.1
  let B := fun x : Z => x.1.1.1.1.2
  let g := fun u : (Z × ℕ) × ℕ =>
    let n := N u.1.1 / q
    let b := B u.1.1 / h
    u.1.1.1.2 u.1.2 u.2 + u.1.1.2 (u.1.2%n) (u.2%b) *
      f.output u.1.1.1.1.2 (u.1.2/n) (u.2/b)
  have t := Fixed.var (F := F) (X := Z)
  have hN : Fixed F N := t.fst.fst.fst.fst.fst
  have hB : Fixed F B := t.fst.fst.fst.fst.snd
  apply Fixed.rectangle hN hB (f := g)
  have u := Fixed.var (F := F) (X := (Z × ℕ) × ℕ)
  have x := u.fst.fst
  have n := (x.seq hN).quot (.num q)
  have b := (x.seq hB).quot (.num h)
  have i := u.fst.snd
  have j := u.snd
  have old := (x.fst.snd.get i).get j
  have part := (x.snd.get (i.rem n)).get (j.rem b)
  have coeffs := f.output_fixed x.fst.fst.snd (i.quot n) (j.quot b)
  exact old.add (part.mul coeffs)

theorem compiled (hq : 0 < q) (hh : 0 < h) (le : q ≤ h) :
    ∃ H K : ℕ, ComputesOn F
      (fun z : Job F × ℕ => valid q h z.2 z.1)
      (fun z => f.program.eval z.2 z.1)
      (fun z => Recipe.time R H (fun d => K*(q^d*h^d)) z.2) := by
  obtain ⟨a,ha⟩ := f.child_code
  obtain ⟨b,hb⟩ := f.join_code
  let K := 8*a + b*(q+1)*(h+1)
  have hbound : ∀ d (x : Job F), valid q h (d+1) x →
      childBound q h a x + joinBound b x ≤ K*(q^d*h^d) := by
    intro d x hx
    obtain ⟨en,eb⟩ := sizes hq hh hx
    unfold childBound joinBound
    rw [en,eb,hx.1,hx.2,pow_succ,pow_succ h]
    have pos : 1 ≤ q^d := pow_pos hq _
    have l := Nat.pow_le_pow_left le d
    have h1 : q^d + 1 ≤ 2*q^d := by omega
    have h2 : q^d + 1 + (h^d + 1) ≤ 4*h^d := by omega
    have h3 : q^d*q+1 ≤ (q+1)*q^d := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q]
      omega
    have h4 : h^d*h+1 ≤ (h+1)*h^d := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm h]
      omega
    calc
      _ ≤ a*(2*q^d)*(4*h^d) + b*((q+1)*q^d)*((h+1)*h^d) := by gcongr
      _ = K*(q^d*h^d) := by unfold K; ring
  obtain ⟨H,hH⟩ := f.program.implement (F := F) (valid q h)
    scalar_fixed (Fixed.lit (X := Job F) 0).empty.empty
    (u := childBound q h a) (v := joinBound b) ha hb
    (fun d => K*(q^d*h^d)) hbound (fun d x hx i _ => f.valid_child hq hh d x hx i)
  exact ⟨H,K,hH⟩

end

/-! The true recurrence scales with the product of the two different outer dimensions. -/
section
open Finset
variable {F : Type} [Field F] [DecidableEq F] {q h R : ℕ} {s : ℝ} {I : Type*}
  {n t : I → ℕ} {A B : I → Grid F}

theorem recurrence (hq : 2 ≤ q) (hh : q ≤ h) (hs : 2 ≤ s)
    (hr : (R:ℝ) < wideTime s q h) (H K : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ,
      (Recipe.time R H (fun a => K*(q^a*h^a)) d : ℝ) ≤ C*wideTime s (q^d) (h^d) := by
  let z := wideTime s q h
  have hqz : (q:ℝ)*h ≤ z := wide_cover (by omega) hs
  have hz : 1 ≤ z := by
    apply le_trans _ hqz
    exact_mod_cast (show 1 ≤ q*h from Nat.mul_pos (by omega) (by omega))
  have gap : 0 < z - R := sub_pos.mpr hr
  obtain ⟨C,hC⟩ := exists_nat_gt (max (H:ℝ) ((H+R*((K:ℝ)+2))/(z-R)))
  have lo : (H:ℝ) ≤ C := (le_max_left _ _).trans hC.le
  have term : H+R*((K:ℝ)+2) ≤ C*(z-R) :=
    (div_le_iff₀ gap).mp ((le_max_right _ _).trans hC.le)
  have aux (d : ℕ) : (Recipe.time R H (fun a => K*(q^a*h^a)) d : ℝ) ≤ C*z^d := by
    induction d with
    | zero => simpa only [Recipe.time,pow_zero,mul_one] using lo
    | succ d ih =>
      have hn : 1 ≤ z^d := one_le_pow₀ hz
      have sm : (q:ℝ)^d*h^d ≤ z^d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hqz d
      rw [Recipe.time,pow_succ z]
      push_cast
      calc
        _ ≤ H*z^d + R*((K:ℝ)*z^d + C*z^d + 2*z^d) := by
          have h₂ := mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)
          have h₁ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) H)
          rw [mul_one] at h₂ h₁
          gcongr
        _ = (H+R*((K:ℝ)+2))*z^d + R*C*z^d := by ring
        _ ≤ C*(z-R)*z^d + R*C*z^d := by gcongr
        _ = _ := by ring
  refine ⟨C,fun d => ?_⟩
  have y : wideTime s (q^d) (h^d) = z^d := by
    unfold z wideTime
    rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (d:ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg _),mul_pow]
  rw [y]
  exact aux d

theorem padded_time (hq : 2 ≤ q) (hh : q ≤ h) (hs : 2 ≤ s)
    (hr : (R:ℝ) < wideTime s q h) (H K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (Recipe.time R H (fun a => K*(q^a*h^a)) (Nat.clog q n) : ℝ) ≤
      C*wideTime s n (h^Nat.clog q n) := by
  obtain ⟨B,hB⟩ := recurrence hq hh hs hr H K
  obtain ⟨C,hC⟩ := exists_nat_gt ((B:ℝ)*(q:ℝ)^(s-1))
  refine ⟨C,fun n hn => (hB _).trans ?_⟩
  have h₀ : (0:ℝ) ≤ s-1 := by linarith
  have hle : ((q^Nat.clog q n:ℕ):ℝ) ≤ q*(n:ℝ) := by exact_mod_cast pad_side hq hn
  unfold wideTime
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hle h₀) (by positivity)) (Nat.cast_nonneg B)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc,← mul_assoc (B:ℝ)]
  exact mul_le_mul_of_nonneg_right hC.le (by positivity)

/-! A block is indexed by its horizontal number. Only the displayed rectangles are copied, with implicit zero default outside the short dimension. -/
section

def width (q h n : ℕ) := h ^ Nat.clog q n

def prepared (q h : ℕ) (x : Job F) (l : ℕ) : Job F :=
  let n := x.1.1
  let w := width q h n
  ((sizesFor q h n).1,rectangle n n x.2.1,
    rectangle n w (fun i j => x.2.2 i (j+w*l)))

def tile (q h : ℕ) (x : Job F) (l : ℕ) :=
  rectangle x.1.1 (width q h x.1.1) (fun i j =>
    dot x.2.1 x.2.2 x.1.1 i (j+width q h x.1.1*l))

omit [DecidableEq F] in
theorem prepared_eq (hq : 2 ≤ q) (x : Job F) (l i j : ℕ)
    (hi : i < x.1.1) (hj : j < width q h x.1.1) :
    dot (prepared q h x l).2.1 (prepared q h x l).2.2 (q^Nat.clog q x.1.1) i j =
      dot x.2.1 x.2.2 x.1.1 i (j+width q h x.1.1*l) := by
  let a := prepared q h x l
  unfold dot
  rw [Fin.sum_univ_eq_sum_range (fun k => a.2.1 i k*a.2.2 k j),
    Fin.sum_univ_eq_sum_range (fun k => x.2.1 i k*x.2.2 k (j+width q h x.1.1*l))]
  calc
    _ = ∑ k ∈ range x.1.1, a.2.1 i k * a.2.2 k j := by
      symm
      apply sum_subset (range_mono (Nat.le_pow_clog hq _))
      intro k _ hk
      have u : x.1.1 ≤ k := Nat.not_lt.mp (fun y => hk (mem_range.mpr y))
      simp [a,prepared,rectangle,u]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      simp only [a,prepared,rectangle_in _ hi (mem_range.mp hk),rectangle_in _ (mem_range.mp hk) hj]

omit [DecidableEq F] in
theorem tile_ok (f : Oblong F q h R) (hq : 2 ≤ q) (hh : q ≤ h)
    (x : Job F) (l : ℕ) :
    rectangle x.1.1 (width q h x.1.1)
      (f.program.eval (Nat.clog q x.1.1) (prepared q h x l)) = tile q h x l := by
  apply rectangle_congr
  intro i j hi hj
  exact (f.correct (by omega) (by omega) _ _ ⟨rfl,rfl⟩ _ _
    (hi.trans_le (Nat.le_pow_clog hq _)) hj).trans (prepared_eq hq x l i j hi hj)

end

/-! Compute the padded dimensions and shifted strips with a paid copy for each block. -/
section
open Elim

theorem width_le (hq : 2 ≤ q) (h₁ : q ≤ h) (m : ℕ) :
    m ≤ width q h m := (Nat.le_pow_clog hq _).trans (Nat.pow_le_pow_left h₁ _)

theorem dims (F : Type) [Field F] [DecidableEq F] (hq : 2 ≤ q) (h : ℕ)
    {T : I → ℝ} (z : Budget T) (b : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F n (fun i => sizesFor q h (n i)) T := by
  obtain ⟨C,v⟩ := size_code F hq h
  apply v.paid n (2*C)
  intro i
  push_cast
  rw [mul_comm (2:ℝ) (C:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [z i,b i]) (Nat.cast_nonneg _)

theorem prep (hq : 2 ≤ q) (h₁ : q ≤ h) (hs : 2 ≤ s)
    (x : I → Job F) (l : I → ℕ) (hn : ∀ i, 0 < (x i).1.1) :
    Paid F (fun i => (x i,l i)) (fun i =>
      (prepared q h (x i) (l i),Nat.clog q (x i).1.1))
      (fun i => wideTime s (x i).1.1 (width q h (x i).1.1)) := by
  let T := fun i => wideTime s (x i).1.1 (width q h (x i).1.1)
  let a := fun i => (x i,l i)
  have hw (i) := width_le hq h₁ (x i).1.1
  have z : Budget T := wide_budget hn hw hs
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  have b := v.fst.fst.fst.seq (dims F hq h z (fun i => (wide_box (hn i) (hw i) hs).1))
  let J := (Job F × ℕ) × Shape
  have y := Fixed.var (X:=J) (F:=F)
  have r := Fixed.var (X:=(J × ℕ) × ℕ) (F:=F)
  have f := r.fst.fst.fst.fst.snd
  have w := r.fst.fst.snd.fst.snd
  have c := (f.fst.get r.fst.snd).get r.snd
  have d := (f.snd.get r.fst.snd).get (r.snd.inc (w.times r.fst.fst.fst.snd))
  have u := v.pair b
  have m := y.fst.fst.fst.fst
  have p := u.seq (Fixed.payRect m m c _ z (fun i => wide_small (hn i) (hw i) hs))
  have t := u.seq (Fixed.payRect m y.snd.fst.snd d _ z (fun i => wide_box (hn i) (hw i) hs))
  exact (b.fst.pair (p.pair t)).pair b.snd

/-! One compiled recursive block with input padding and output truncation included. -/
section

theorem paid_tile (f : Oblong F q h R) (hq : 2 ≤ q) (h₁ : q ≤ h) (hs : 2 ≤ s)
    (hr : (R:ℝ) < wideTime s q h)
    (x : I → Job F) (l : I → ℕ) (hn : ∀ i, 0 < (x i).1.1) :
    Paid F (fun i => (x i,l i)) (fun i => tile q h (x i) (l i))
      (fun i => wideTime s (x i).1.1 (width q h (x i).1.1)) := by
  let T := fun i => wideTime s (x i).1.1 (width q h (x i).1.1)
  let a := fun i => (x i,l i)
  let b := fun i => (prepared q h (x i) (l i),Nat.clog q (x i).1.1)
  have hw (i) := width_le hq h₁ (x i).1.1
  have z : Budget T := wide_budget hn hw hs
  have u := prep hq h₁ hs x l hn
  obtain ⟨H,K,p,e⟩ := f.compiled (by omega) (by omega) h₁
  obtain ⟨C,g⟩ := padded_time hq h₁ hs hr H K
  have y : Paid F b (fun i => f.program.eval (b i).2 (b i).1) T := by
    refine ⟨p,C,fun i => ?_⟩
    obtain ⟨d,r⟩ := e (b i) ⟨rfl,rfl⟩
    exact ⟨d,(Nat.cast_le.mpr r).trans (g _ (hn i))⟩
  have s₀ := Paid.input (F:=F) (a:=a) (T:=T)
  have arg := (s₀.fst.fst.fst.pair u.fst.fst.snd).pair (u.seq y)
  let J := (ℕ × ℕ) × Grid F
  have v := Fixed.var (F:=F) (X:=J)
  have r := Fixed.var (F:=F) (X:=(J × ℕ) × ℕ)
  have t := (r.fst.fst.snd.get r.fst.snd).get r.snd
  exact (arg.seq (Fixed.payRect v.fst.fst v.fst.snd t _ z
    (fun i => wide_box (hn i) (hw i) hs))).congr (fun i => f.tile_ok hq h₁ _ _)

def tiles (q h : ℕ) (x : Job F) (t : ℕ) :=
  tab (Formula.zeroGrid F) (t/width q h x.1.1+1) (tile q h x)

omit [DecidableEq F] in
theorem tiles_ok (x : Job F) (t : ℕ) (hw : 0 < width q h x.1.1) (b : x.1.2 = x.1.1) :
    let w := width q h x.1.1
    rectangle x.1.1 t (fun i j => tiles q h x t (j/w) i (j%w)) = NR53.wide x t := by
  intro w
  apply rectangle_congr
  intro i j hi hj
  have le : j/w < t/w+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  unfold w at le
  simp only [tiles,w,tab_in _ _ le,tile,rectangle_in _ hi (Nat.mod_lt j hw),Nat.mod_add_div,b]

end

/-! Use a paid horizontal tiling of variable-width rectangular products with at most one final incomplete block. -/
section
variable {C : ℕ}

theorem tiles_cost {n t w : ℕ} (s : ℝ) (u : w ≤ C*t) :
    (↑(t/w+1):ℝ)*wideTime s n w ≤ ((C+1:ℕ):ℝ)*wideTime s n t := by
  have p : (t/w+1)*w ≤ (C+1)*t := by
    rw [add_mul,one_mul,add_mul,one_mul]
    have := Nat.div_mul_le_self t w
    omega
  unfold wideTime
  rw [mul_left_comm, mul_left_comm (↑(C+1:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast p) (by positivity)

theorem cover (f : Oblong F q h R) (hq : 2 ≤ q) (h₁ : q ≤ h) (hs : 2 ≤ s)
    (hr : (R:ℝ) < wideTime s q h)
    (x : I → Job F) (t : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (hw : ∀ i, (x i).1.1 ≤ t i)
    (b : ∀ i, (x i).1.2 = (x i).1.1)
    (hx : ∀ i, width q h (x i).1.1 ≤ C*t i) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => wideTime s (x i).1.1 (t i)) := by
  let T := fun i => wideTime s (x i).1.1 (t i)
  let w := fun i => width q h (x i).1.1
  let U := fun i => wideTime s (x i).1.1 (w i)
  let a := fun i => (x i,t i)
  let n := fun i => t i / w i + 1
  have ht : ∀ i, 0 < t i := fun i => lt_of_lt_of_le (hn i) (hw i)
  have B : Budget T := wide_budget hn hw hs
  have D : Budget U := wide_budget hn (fun i => width_le hq h₁ _) hs
  have inp := Paid.input (F := F) (a := a) (T := T)
  have g : Paid F a w T :=
    (inp.fst.fst.fst.seq (dims F hq h B (fun i => (wide_box (hn i) (hw i) hs).1))).fst.snd
  have num : Paid F a n T := (inp.snd.pair g).thenFixed
    ((Fixed.left.quot Fixed.right).inc (.num 1)) B
  have base : Paid F a (fun _ => Formula.zeroGrid F) T :=
    (Fixed.lit 0).empty.empty.paid a B
  have array : Paid F a (fun i => tiles q h (x i) (t i)) T := by
    apply Paid.tabulate (f := fun i => tile q h (x i)) B D (C+1)
      (fun i => tiles_cost s (hx i)) num base
    have src := Paid.input (F := F) (a := fun j : Tick n => (a j.1,j.2.val))
      (T := fun j => U j.1)
    exact (src.fst.fst.pair src.snd).seq (f.paid_tile (I := Tick n) hq h₁ hs hr
      (fun j => x j.1) (fun j => j.2.val) (fun j => hn j.1))
  have arg := (inp.fst.fst.fst.pair inp.snd).pair (g.pair array)
  let J := (ℕ × ℕ) × ℕ × Mem (Grid F)
  have v := Fixed.var (F := F) (X := J)
  have r := Fixed.var (F := F) (X := (J × ℕ) × ℕ)
  have m := r.fst.fst.snd.fst
  have cell := ((r.fst.fst.snd.snd.get (r.snd.quot m)).get r.fst.snd).get (r.snd.rem m)
  exact (arg.seq (Fixed.payRect v.fst.fst v.fst.snd cell _ B (fun i =>
    wide_box (hn i) (hw i) hs))).congr (fun i => tiles_ok _ _
      ((hn i).trans_le (width_le hq h₁ _)) (b i))

end

end

end

end NR53.Oblong
