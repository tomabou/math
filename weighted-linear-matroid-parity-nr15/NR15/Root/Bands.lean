import NR15.Root.Query

/-! A long side need not fit a bounded power of the black scale.
We tile by a positive runtime width w, preserving zero-size cases. -/
set_option autoImplicit false
namespace NR15.Root.Bands
open NR53
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {F : Type} [Field F] {I : Type*} {w n m l : ℕ} {M N : Grid F}

def count (n w : ℕ) := n / w + 1

theorem count_pos (n w : ℕ) : 0 < count n w := Nat.zero_lt_succ _

theorem cover (n : ℕ) (hw : 0 < w) : n ≤ count n w * w := by
  rw [count,Nat.succ_mul,mul_comm (n / w) w]
  have := Nat.mod_add_div n w
  have := Nat.mod_lt n hw
  omega

theorem modest (_hw : 0 < w) (hn : w ≤ n) : count n w * w ≤ 2*n := by
  rw [count,Nat.succ_mul]
  have := Nat.div_mul_le_self n w
  omega

def tile (M : Grid F) (w l b : ℕ) : Grid F :=
  rectangle w l fun i j => M (i+w*b) j

def band (M N : Grid F) (w l m b : ℕ) :=
  Rect.multiply (tile M w l b) N w l m

def collect (n m w : ℕ) (D : Mem (Grid F)) : Grid F :=
  rectangle n m fun i j => D (i/w) (i%w) j

theorem correct (M N : Grid F) (n l m : ℕ) (hw : 0 < w) :
    collect n m w (tab (Formula.zeroGrid F) (count n w) (band M N w l m)) =
    Rect.multiply M N n l m := by
  apply rectangle_congr
  intro i j hi hj
  have le : i/w < count n w := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  have rem := Nat.mod_lt i hw
  rw [tab_in _ _ le,band,Rect.multiply_in rem hj]
  apply Finset.sum_congr rfl
  intro k _
  rw [tile,rectangle_in _ rem k.isLt,Nat.mod_add_div]

variable [DecidableEq F] {X : Type} {input : I → X}
  {T W x y z : I → ℝ} {ε : ℝ}
  {r rows cols inner width b : I → ℕ} {d : ℕ}
  {a f : I → Grid F}

theorem pay_tile (budget : Budget W)
    (box : ∀ i, (width i:ℝ) ≤ W i ∧ (inner i:ℝ) ≤ W i ∧ (width i:ℝ)*inner i ≤ W i)
    (hw : Paid F input width W) (hl : Paid F input inner W)
    (ha : Paid F input a W) (hb : Paid F input b W) :
    Paid F input (fun i => tile (a i) (width i) (inner i) (b i)) W := by
  let H := (ℕ × ℕ) × Grid F × ℕ
  have u := Fixed.var (F := F) (X := H)
  have v := Fixed.var (F := F) (X := (H × ℕ) × ℕ)
  have x := v.fst.fst
  have t := (x.snd.fst.get (v.fst.snd.inc (x.fst.fst.times x.snd.snd))).get v.snd
  exact ((hw.pair hl).pair (ha.pair hb)).seq (u.fst.fst.payRect u.fst.snd t _ budget box)

theorem pay_collect {D : I → Mem (Grid F)} (budget : Budget T)
    (box : ∀ i, (rows i:ℝ) ≤ T i ∧ (cols i:ℝ) ≤ T i ∧ (rows i:ℝ)*cols i ≤ T i)
    (hn : Paid F input rows T) (hm : Paid F input cols T)
    (hw : Paid F input width T) (hD : Paid F input D T) :
    Paid F input (fun i => collect (rows i) (cols i) (width i) (D i)) T := by
  let H := (ℕ × ℕ) × ℕ × Mem (Grid F)
  have u := Fixed.var (F := F) (X := H)
  have v := Fixed.var (F := F) (X := (H × ℕ) × ℕ)
  have x := v.fst.fst
  have t := ((x.snd.snd.get (v.fst.snd.quot x.snd.fst)).get
    (v.fst.snd.rem x.snd.fst)).get v.snd
  exact ((hn.pair hm).pair (hw.pair hD)).seq (u.fst.fst.payRect u.fst.snd t _ budget box)

theorem bigger (hw : ∀ i, 0 < width i) (bud : Budget W)
    (total : ∀ i, count (rows i) (width i) * W i ≤ T i)
    (box : ∀ i, (width i:ℝ) ≤ W i ∧ (cols i:ℝ) ≤ W i ∧ (width i:ℝ)*cols i ≤ W i)
    (i : I) : (rows i:ℝ) ≤ T i ∧ (cols i:ℝ) ≤ T i ∧ (rows i:ℝ)*cols i ≤ T i := by
  have le : (rows i:ℝ) ≤ count (rows i) (width i) * (width i:ℝ) := by
    exact_mod_cast cover (rows i) (hw i)
  obtain ⟨a,b,c⟩ := box i
  have t : (1:ℝ) ≤ count (rows i) (width i) := by exact_mod_cast count_pos ..
  refine ⟨le.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans (total i)),
    b.trans ((le_mul_of_one_le_left (bud.nonneg i) t).trans (total i)),?_⟩
  refine (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans (total i)

theorem pull {J : Type*} {n : I → ℕ} (side : Rect.Side r n x d) (g : J → I) :
    Rect.Side (fun i => r (g i)) (fun i => n (g i)) (fun i => x (g i)) d :=
  ⟨fun _ => side.pos _,fun _ => side.small _,fun _ => side.fit _⟩

theorem tall (slack : 0 < ε) (pos : ∀ i, 0 < r i) (size : ∀ i, 0 < width i)
    (row : Rect.Side r width x d) (col : Rect.Side r cols y d) (mid : Rect.Side r inner z d)
    (cap : ∀ i, (r i:ℝ)^(U (x i) (y i) (z i) + ε) ≤ W i)
    (log : ∀ i, (logFactor (r i):ℝ) ≤ W i)
    (total : ∀ i, count (rows i) (width i) * W i ≤ T i)
    (hr : Paid F input r T) (hn : Paid F input rows T) (hw : Paid F input width T)
    (hl : Paid F input inner T) (hm : Paid F input cols T)
    (ha : Paid F input a T) (hf : Paid F input f T) :
    Paid F input (fun i => Rect.multiply (a i) (f i) (rows i) (inner i) (cols i)) T := by
  have budget : Budget W := fun i =>
    (show (1:ℝ) ≤ logFactor (r i) by exact_mod_cast logFactor_pos _).trans (log i)
  let n := fun i => count (rows i) (width i)
  have bt : Budget T := ((Budget.of_nat (fun i => count_pos (rows i) (width i))).mul
    budget).grow total
  have bound (i) := Rect.TensorRule.pairs (row.pos i) (col.pos i) (mid.pos i)
  simp only [max_le_iff] at bound
  have cover' := FactorCode.cover slack pos row col (fun i => (bound i).1) cap
  have tile' := FactorCode.cover slack pos row mid (fun i => (bound i).2.1) cap
  let H := (ℕ × ℕ × ℕ × ℕ × ℕ) × Grid F × Grid F
  let v : I → H := fun i => ((r i,rows i,width i,inner i,cols i),a i,f i)
  have inp : Paid F input v T :=
    (hr.pair (hn.pair (hw.pair (hl.pair hm)))).pair (ha.pair hf)
  have z := Fixed.var (F := F) (X := H)
  have num : Paid F v n T := ((z.fst.snd.fst.quot z.fst.snd.snd.fst).inc (.num 1)).paid v bt
  have base : Paid F v (fun _ => Formula.zeroGrid F) T := (Fixed.lit 0).empty.empty.paid v bt
  have data : Paid F v (fun i => tab (Formula.zeroGrid F) (n i)
      (band (a i) (f i) (width i) (inner i) (cols i))) T := by
    apply Paid.tabulate (f := fun i => band (a i) (f i) (width i) (inner i) (cols i))
      bt budget 1 (by simpa using total) num base
    let g := fun j : Tick n => j.1
    have k := Paid.input (F := F) (a := fun j : Tick n => (v j.1,j.2.val))
      (T := fun j => W j.1)
    have src := k.fst.fst
    have len := src.snd.snd
    have copy := pay_tile (budget.pull g) (fun j => tile' j.1)
      len.fst len.snd.fst k.fst.snd.fst k.snd
    exact Rect.dynamic slack (fun j => pos (g j)) (pull row g) (pull col g) (pull mid g)
      (fun j => cap _) (fun j => log _) src.fst len.fst len.snd.fst len.snd.snd
      copy k.fst.snd.snd
  exact (pay_collect bt (bigger size budget total cover') hn hm hw (inp.seq data)).congr
    (fun i => correct _ _ _ _ _ (size i))

end NR15.Root.Bands
