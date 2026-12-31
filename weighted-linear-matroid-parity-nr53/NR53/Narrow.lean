import NR53.RootWidth

/-! Decomposition along the inner dimension, including a partial final
tile. Reads in that last tile are guarded by the true input length. -/
set_option autoImplicit false
namespace NR53
section
open Finset
variable {F : Type} [Field F]

def chunk (x : Job F) (t h l : ℕ) : Job F :=
  ((x.1.1,h),
    rectangle x.1.1 h (fun i k => if h*l+k < x.1.2 then x.2.1 i (h*l+k) else 0),
    rectangle h t (fun k j => if h*l+k < x.1.2 then x.2.2 (h*l+k) j else 0))

def summand (x : Job F) (i j k : ℕ) : F :=
  if k < x.1.2 then x.2.1 i k * x.2.2 k j else 0

def partialSum (x : Job F) (t h l : ℕ) : Grid F :=
  rectangle x.1.1 t (fun i j => ∑ k ∈ range (h*l), summand x i j k)

def addTable (n t : ℕ) (A B : Grid F) : Grid F :=
  rectangle n t (fun i j => A i j + B i j)

theorem chunk_eq (x : Job F) (t h l : ℕ) {i j : ℕ} (hi : i < x.1.1) (hj : j < t) :
    wide (chunk x t h l) t i j = ∑ k ∈ range h, summand x i j (h*l+k) := by
  unfold wide
  rw [rectangle_in _ (show i < (chunk x t h l).1.1 from hi) hj,dot]
  rw [← Fin.sum_univ_eq_sum_range (fun k => summand x i j (h*l+k))]
  dsimp only [chunk]
  apply sum_congr rfl
  intro k _
  have hk : k.val < h := k.isLt
  rw [rectangle_in _ hi hk,rectangle_in _ hk hj,summand]
  split <;> simp

theorem partial_zero (x : Job F) (t h : ℕ) : partialSum x t h 0 = Formula.zeroGrid F := by
  funext i j
  by_cases hi : i < x.1.1 <;> simp [partialSum,rectangle,tab,Formula.zeroGrid,hi]

theorem partial_more (x : Job F) (t h l : ℕ) :
    addTable x.1.1 t (partialSum x t h l) (wide (chunk x t h l) t) =
      partialSum x t h (l+1) := by
  apply rectangle_congr
  intro i j hi hj
  rw [partialSum,rectangle_in _ hi hj,chunk_eq x t h l hi hj,Nat.mul_succ,sum_range_add]

theorem partial_end (x : Job F) (t h : ℕ) (hh : 0 < h) :
    partialSum x t h (x.1.2/h+1) = wide x t := by
  apply rectangle_congr
  intro i j _ _
  rw [dot,Fin.sum_univ_eq_sum_range (fun k => x.2.1 i k * x.2.2 k j)]
  calc
    _ = ∑ k ∈ range x.1.2, summand x i j k := by
      symm
      apply sum_subset (range_mono (Nat.lt_mul_div_succ x.1.2 hh).le)
      intro k _ h
      exact ite_eq_right (mt mem_range.mpr h)
    _ = _ := sum_congr rfl (fun k h => ite_eq_left (mem_range.mp h))

end

/-! Compiling the two input slices and the addition of a thin block
product to an accumulator. All bounds hold uniformly in the block index. -/
section
open Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev Slice (F : Type) := ((Job F × ℕ) × ℕ) × ℕ

theorem paid_chunk (x : I → Job F) (t h l : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (ht : ∀ i, (x i).1.1 ≤ t i)
    (hh : ∀ i, h i ≤ (x i).1.1) (hs : 2 ≤ s) :
    Paid F (fun i => (((x i,t i),h i),l i))
      (fun i => (chunk (x i) (t i) (h i) (l i),t i))
      (fun i => wideTime s (x i).1.1 (t i)) := by
  let a := fun i => (((x i,t i),h i),l i)
  have B := wide_budget hn ht hs
  have v := Fixed.var (F := F) (X := Slice F)
  have j := v.fst.fst.fst
  have n := j.fst.fst
  have w := v.fst.snd
  have u := Fixed.var (F := F) (X := (Slice F × ℕ) × ℕ)
  have y := u.fst.fst
  have b := y.fst.fst.fst
  have off := y.fst.snd.times y.snd
  have i := u.fst.snd
  have k := u.snd
  have left := off.inc k
  have right := off.inc i
  have p := Fixed.by_test (left.lt b.fst.snd) ((b.snd.fst.get i).get left) (.lit 0)
  have q := Fixed.by_test (right.lt b.fst.snd) ((b.snd.snd.get right).get k) (.lit 0)
  have pos := fun i => (hn i).trans_le (ht i)
  have g := Fixed.payRect n w p a B (fun i =>
    box_le (hn i) (pos i) le_rfl ((hh i).trans (ht i)) (wide_cover (hn i) hs))
  have f := Fixed.payRect w v.fst.fst.snd q a B (fun i =>
    box_le (hn i) (pos i) (hh i) le_rfl (wide_cover (hn i) hs))
  exact (((n.pair w).paid a B).pair (g.pair f)).pair (v.fst.fst.snd.paid a B)

theorem paid_addTable (n t : I → ℕ) (A B : I → Grid F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ t i) (hs : 2 ≤ s) :
    Paid F (fun i => ((n i,t i),A i,B i))
      (fun i => addTable (n i) (t i) (A i) (B i))
      (fun i => wideTime s (n i) (t i)) := by
  have y := Fixed.var (F := F) (X := Job F)
  have u := Fixed.var (F := F) (X := (Job F × ℕ) × ℕ)
  have a := u.fst.fst.snd
  have v := ((a.fst.get u.fst.snd).get u.snd).add ((a.snd.get u.fst.snd).get u.snd)
  exact Fixed.payRect y.fst.fst y.fst.snd v _ (wide_budget hn ht hs)
    (fun i => wide_box (hn i) (ht i) hs)

theorem ProductSpec.accumulate (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (x : I → Job F) (t l : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (ht : ∀ i, (x i).1.1 ≤ t i) :
    let h := fun i => roof (x i).1.1
    Paid F (fun i => ((((x i,t i),h i),l i),partialSum (x i) (t i) (h i) (l i)))
      (fun i => partialSum (x i) (t i) (h i) (l i+1))
      (fun i => wideTime s (x i).1.1 (t i)) := by
  intro h
  let a := fun i => ((((x i,t i),h i),l i),partialSum (x i) (t i) (h i) (l i))
  let T := fun i => wideTime s (x i).1.1 (t i)
  have src := Paid.input (F := F) (a := a) (T := T)
  have le : ∀ i, h i ≤ (x i).1.1 := fun i => roof_le (hn i)
  have arg := src.fst.seq (paid_chunk x t h l hn ht le hs)
  have prod := arg.seq (P.wide hs (fun i => chunk (x i) (t i) (h i) (l i)) t
    hn ht le (fun i => roof_thin (hn i)))
  have raw := src.fst.fst.fst
  have pre := (raw.fst.fst.fst.pair raw.snd).pair (src.snd.pair prod)
  apply (pre.seq (paid_addTable (fun i => (x i).1.1) t _ _ hn ht hs)).congr
  exact fun i => partial_more (x i) (t i) (h i) (l i)

/-! X.1, arbitrary inner width. The proof also covers a zero inner
dimension, without a divisibility or a genericity assumption. -/
noncomputable def narrowTime (s : ℝ) (n b t : ℕ) :=
  (1 + b/Real.sqrt n) * wideTime s n t

theorem ProductSpec.narrow (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (x : I → Job F) (t : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (ht : ∀ i, (x i).1.1 ≤ t i) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => narrowTime s (x i).1.1 (x i).1.2 (t i)) := by
  let n := fun i => (x i).1.1
  let b := fun i => (x i).1.2
  let h := fun i => roof (n i)
  let c := fun i => b i / h i + 1
  let T := fun i => narrowTime s (n i) (b i) (t i)
  let U := fun i => wideTime s (n i) (t i)
  let a := fun i => (x i,t i)
  have D : Budget U := wide_budget hn ht hs
  have cover : ∀ i, U i ≤ T i := fun i =>
    le_mul_of_one_le_left (D.nonneg i) (le_add_of_nonneg_right (by positivity))
  have B : Budget T := D.grow cover
  have src := Paid.input (F := F) (a := a) (T := T)
  have dim : Paid F a h T := src.fst.fst.fst.seq
    (paid_roof F n B hn (fun i => (wide_box (hn i) (ht i) hs).1.trans (cover i)))
  let src' := fun i => (a i,h i)
  apply (src.pair dim).seq
  have y := Fixed.var (F := F) (X := (Job F × ℕ) × ℕ)
  have count : Paid F src' c T :=
    ((y.fst.fst.fst.snd.quot y.snd).inc (.num 1)).paid src' B
  let state := fun i => partialSum (x i) (t i) (h i)
  apply Paid.congr (b := fun i => state i (c i)) _
    (fun i => partial_end (x i) (t i) (h i) (roof_pos _))
  apply Paid.loop (s := state) B D 1 _ count
  · apply ((Fixed.lit 0).empty.empty.paid src' B).congr
    exact fun i => (partial_zero _ _ _).symm
  · exact P.accumulate hs (fun j : Tick c => x j.1) (fun j => t j.1) (fun j => j.2.val)
      (fun j => hn j.1) (fun j => ht j.1)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (roof_count (hn i) (b i)) (D.nonneg _)

end

end NR53
