import NR53.PageSparseChange
import NR53.PageSparseBackward

/-! Scalar implementations of the two-endpoint clock and the clamped entrance lookup. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

section
variable {X : Type} {v₀ : X → Lists F} {j₀ k₀ i₁ : X → ℕ}

theorem fixed_watch (v : Fixed F v₀) (j : Fixed F j₀) (k : Fixed F k₀) :
    Fixed F (fun x => watch (v₀ x) (j₀ x) (k₀ x)) := by
  have b := v.snd.snd.get j
  have g := v.fst.fst.fst.snd.fst.snd
  have h := (g.get b).snd.snd
  exact (k.eq (b.inc (.num 1))).branch (h.fst.plus h.snd.fst) (g.get k).snd.snd.fst

theorem fixed_max (a : Fixed F j₀) (b : Fixed F k₀) :
    Fixed F (fun x => max (j₀ x) (k₀ x)) := by
  apply ((a.lt b).branch b a).congr
  intro x
  by_cases y : j₀ x < k₀ x
  · simp [y,max_eq_right y.le]
  simp [y,max_eq_left (le_of_not_gt y)]

theorem fixed_span (v : Fixed F v₀) (k : Fixed F k₀) (i : Fixed F i₁) :
    Fixed F (fun x => partSpan (v₀ x) (k₀ x) (i₁ x)) := by
  have d := v.fst.snd.snd.snd
  have tag := d.get k
  have l := tag.snd
  have r := (d.get (k.inc (.num 1))).snd
  have e := ((v.fst.snd.fst.snd.snd.get tag.fst).snd.get i)
  exact (e.lt r).branch
    ((fixed_watch v tag.fst r).minus (fixed_watch v tag.fst (fixed_max l e))) (.int 0)

end

/-! Tabulate a row of field differences. Only a scalar pair is read at the end of each binary search. -/
section
open Phys.Reader.Collect.Balance

def valueFee (n h : ℕ) := line n * (logFactor h:ℝ)
theorem value_min (n h : ℕ) : 1 ≤ valueFee n h :=
  one_le_mul_of_one_le_of_one_le (line_pos _) (by exact_mod_cast logFactor_pos _)

theorem value_width (n h : ℕ) : (n:ℝ) ≤ valueFee n h :=
  (line_size _).trans (le_mul_of_one_le_right (zero_le_one.trans (line_pos _))
    (by exact_mod_cast logFactor_pos _))

abbrev Sample (F : Type) := Mem (Pile F) × ℕ × Mem ℤ

def Bounded (M : Mem (Pile F)) (n h : ℕ) := ∀ i < n, (M i).2.1 ≤ h

theorem paid_sample (a : ι → Sample F) (h : ι → ℕ)
    (g : ∀ i, Bounded (a i).1 (a i).2.1 (h i)) :
    Paid F a (fun i => sampleAt (a i).1 (a i).2.1 (a i).2.2)
      (fun i => valueFee (a i).2.1 (h i)) := by
  let n := fun i => (a i).2.1
  let b := fun i => (logFactor (h i):ℝ)
  have y : Budget b := Budget.of_nat (fun _ => logFactor_pos _)
  have c (i) : (n i:ℝ)*b i ≤ ((1:ℕ):ℝ)*valueFee (n i) (h i) := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (line_size _) (y.nonneg _)
  have u : Budget (fun i => valueFee (n i) (h i)) := fun _ => value_min ..
  refine Paid.tabulate (n:=n) (base:=fun _ => (0,0)) (f:=fun i j =>
      (0,-Phys.Reader.Collect.Balance.probe ((a i).1 j) ((a i).2.2 j))) u y 1 c
    Paid.input.snd.fst (((Fixed.num 0).pair (.lit 0)).paid _ u) ?_
  have e := Fixed.var (F:=F) (X:=Sample F × ℕ)
  have v := (e.fst.fst.get e.snd).pair (e.fst.snd.snd.get e.snd)
  have k : Budget (fun j : Tick n => b j.1) := fun _ => y _
  have z := (v.paid (fun j : Tick n => (a j.1,j.2.val)) k).seq
    ((paid_probe _).mono (fun j => Nat.cast_le.mpr (logFactor_mono (g j.1 j.2.val j.2.isLt))))
  have l := Fixed.var (F:=F) (X:=F)
  have q := (Fixed.num 0).pair ((Fixed.lit 0).sub l)
  have l' : Fixed F (fun t : F => ((0:ℕ),-t)) := q.congr (fun _ => by simp)
  exact z.thenFixed l' k

end

/-! Per-section update of all suffix lengths and the corresponding sample row. -/
abbrev Address (F : Type) := Mem (Pile F) × Lists F
abbrev Progress (F : Type) := (Address F × ℕ) × Stock F

def turn (p : Progress F) := p.1.1.2.1.2.2.1-(p.1.2+1)

theorem paid_prepend (a : ι → Progress F) (h : ι → ℕ)
    (g : ∀ i, Bounded (a i).1.1.1 (a i).1.1.2.1.1.width (h i)) :
    Paid F a (fun i => prepend (a i).1.1.1 (a i).1.1.2 (turn (a i)) (a i).2)
      (fun i => valueFee (a i).1.1.2.1.1.width (h i)) := by
  have b : Budget (fun i => valueFee (a i).1.1.2.1.1.width (h i)) := fun _ => value_min ..
  have u := Fixed.var (F:=F) (X:=Progress F)
  have v := u.fst.fst.snd
  have d := v.fst.snd.snd
  have k : Fixed F (turn (F:=F)) := d.fst.dec (u.fst.snd.inc (.num 1))
  have z := Fixed.var (F:=F) (X:=Progress F × ℕ)
  have y := fixed_span z.fst.fst.fst.snd (z.fst.seq k) z.snd
  have n := v.fst.fst.fst.snd.fst.fst
  have l := n.payTab (.int 0) ((z.fst.snd.fst.get z.snd).plus y) a b (fun _ => value_width ..)
  have s := ((u.fst.fst.fst.paid a b).pair ((n.paid a b).pair l)).seq (paid_sample _ h g)
  have p := u.snd.snd.pair (d.snd.get k).snd
  have t := Fixed.var (F:=F) (X:=(Book F × ℕ) × Mem (ℕ × F))
  exact l.pair (((p.paid a b).pair s).thenFixed (t.fst.fst.put t.fst.snd t.snd) b)

/-! Charged reverse traversal of the actual list of split sections. The height bound is only a proof index. -/
def sumFee (n h k : ℕ) := ((k:ℝ)+1) * valueFee n h

theorem sum_min (n h k : ℕ) : 1 ≤ sumFee n h k :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (value_min ..)

theorem paid_samples (a : ι → Address F) (h : ι → ℕ)
    (g : ∀ i, Bounded (a i).1 (a i).2.1.1.width (h i)) :
    Paid F a (fun i => samples (a i).1 (a i).2)
      (fun i => sumFee (a i).2.1.1.width (h i) (a i).2.1.2.2.1) := by
  let n := fun i => (a i).2.1.2.2.1
  let b := fun i => valueFee (a i).2.1.1.width (h i)
  let H := fun i => sumFee (a i).2.1.1.width (h i) (n i)
  have c : Budget H := fun _ => sum_min ..
  have r : Budget b := fun _ => value_min ..
  have l (i) : b i ≤ H i :=
    le_mul_of_one_le_left (r.nonneg _) (le_add_of_nonneg_left (by positivity))
  have v := Fixed.var (F:=F) (X:=Address F)
  have t := (v.fst.pair (v.snd.fst.fst.fst.snd.fst.fst.pair (Fixed.int 0).empty)).paid a c
  have s := t.seq ((paid_sample _ h g).mono l)
  have d := ((Fixed.int 0).empty.paid a c).pair
    (s.thenFixed (Fixed.var (F:=F) (X:=Mem (ℕ × F))).empty c)
  suffices Paid F a (fun i => reverseWalk (a i).1 (a i).2 (n i)) H from this.snd
  refine Paid.loop (s:=fun i => reverseWalk (a i).1 (a i).2) (n:=n) c r 1 ?_
    (v.snd.fst.snd.snd.fst.paid a c) d
    (paid_prepend _ (fun j : Tick n => h j.1) (fun j => g j.1))
  intro i
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (r.nonneg _)

/-! An explicit bill linear in both the record count and the number of axes up to logarithms, in addition to the split product. -/
def sparsePrice (δ : ℝ) (n c d l h : ℕ) :=
  2 * charge δ n (4*d+2) l +
    20*((d:ℝ)+l+1)*(c+((n:ℝ)+1)*((logFactor c:ℝ)+logFactor h+1))

theorem price_split (δ : ℝ) (a : Operand F) (l h : ℕ) :
    let d := (rowSet a.2.width a.1).card
    directoryFee δ a l + sumFee a.2.width h (4*d+2+l) ≤ sparsePrice δ a.2.width a.2.count d l h := by
  dsimp only
  unfold directoryFee planBill rowBill pageFee rowTime finalBill rankUnit bill
    limit sumFee valueFee Branched.Reduce.line sparsePrice
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem price_min (δ : ℝ) (n c d l h : ℕ) : 1 ≤ sparsePrice δ n c d l h := by
  have e : 0 ≤ 2 * charge δ n (4*d+2) l := mul_nonneg (by norm_num) (charge_nn ..)
  refine le_trans ?_ (le_add_of_nonneg_left e)
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (by positivity))
  exact le_trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_left (by positivity))) (le_add_of_nonneg_left (by positivity))

/-! Monotone price in all integral bounds. The height argument is a cap on occupied pile depth. -/
theorem price_mono (e : 0 < δ) {n' c' d' l' h' c d h : ℕ}
    (a : n ≤ n') (b : c ≤ c') (f : d ≤ d') (g : l ≤ l') (j : h ≤ h') :
    sparsePrice δ n c d l h ≤ sparsePrice δ n' c' d' l' h' := by
  have u := logFactor_mono b
  have v := logFactor_mono j
  have w := logFactor_mono a
  unfold sparsePrice
  refine add_le_add (mul_le_mul_of_nonneg_left (charge_mono e a (by omega) g) (by norm_num)) ?_
  gcongr

end Compressed
end Pages

end NR53.Postorder.Split
