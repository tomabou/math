import NR15.Root.Bands

/-! Both orientations of a physical rectangle. The long dimension
is billed by the actual number of runtime bands, including the last
partial band. -/
set_option autoImplicit false
namespace NR15.Root.Bands
open NR53
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U load dStar)
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {input : I → X} {T W x y z : I → ℝ} {ε : ℝ}
  {r n m q w : I → ℕ} {d : ℕ}
  {a b : I → Grid F}

structure Shape (r n m q w : I → ℕ) (x y z W T : I → ℝ) (d : ℕ) (ε : ℝ) : Prop where
  slack : 0 < ε
  pos : ∀ i, 0 < r i
  size : ∀ i, 0 < w i
  row : Rect.Side r w x d
  col : Rect.Side r m y d
  mid : Rect.Side r q z d
  cap : ∀ i, (r i:ℝ)^(U (x i) (y i) (z i) + ε) ≤ W i
  log : ∀ i, (logFactor (r i):ℝ) ≤ W i
  total : ∀ i, count (n i) (w i) * W i ≤ T i

def Box (n m : I → ℕ) (T : I → ℝ) :=
  ∀ i, (n i:ℝ) ≤ T i ∧ (m i:ℝ) ≤ T i ∧ (n i:ℝ)*m i ≤ T i

theorem Box.flip (a : Box n m T) : Box m n T :=
  fun i => ⟨(a i).2.1,(a i).1,by rw [mul_comm]; exact (a i).2.2⟩

namespace Shape
variable (h : Shape r n m q w x y z W T d ε)
include h

theorem per_band : Budget W := fun i =>
  (show (1:ℝ) ≤ logFactor (r i) by exact_mod_cast logFactor_pos _).trans (h.log i)

theorem le (i : I) : W i ≤ T i :=
  (le_mul_of_one_le_left (h.per_band.nonneg i)
    (show (1:ℝ) ≤ count (n i) (w i) by exact_mod_cast count_pos ..)).trans (h.total i)

theorem budget : Budget T := h.per_band.grow h.le

theorem areas : Box n m T ∧ Box n q T ∧ Box q m T := by
  have bound (i) := Rect.TensorRule.pairs (h.row.pos i) (h.col.pos i) (h.mid.pos i)
  simp only [max_le_iff] at bound
  have nm := FactorCode.cover h.slack h.pos h.row h.col (fun i => (bound i).1) h.cap
  have nq := FactorCode.cover h.slack h.pos h.row h.mid (fun i => (bound i).2.1) h.cap
  have qm := FactorCode.cover h.slack h.pos h.mid h.col (fun i => (bound i).2.2) h.cap
  refine ⟨bigger h.size h.per_band h.total nm,bigger h.size h.per_band h.total nq,?_⟩
  intro i
  exact ⟨(qm i).1.trans (h.le i),(qm i).2.1.trans (h.le i),(qm i).2.2.trans (h.le i)⟩

theorem multiply (hr : Paid F input r T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hq : Paid F input q T) (hm : Paid F input m T)
    (ha : Paid F input a T) (hb : Paid F input b T) :
    Paid F input (fun i => Rect.multiply (a i) (b i) (n i) (q i) (m i)) T :=
  tall h.slack h.pos h.size h.row h.col h.mid h.cap h.log h.total hr hn hw hq hm ha hb

end Shape

def transpose (n m : ℕ) (A : Grid F) : Grid F :=
  rectangle m n fun i j => A j i

omit [DecidableEq F] in
theorem flipped (n m q : ℕ) (A B : Grid F) :
    transpose m n (Rect.multiply (transpose q m B) (transpose n q A) m q n) =
    Rect.multiply A B n q m := by
  apply rectangle_congr
  intro i j hi hj
  rw [Rect.multiply_in hj hi]
  apply Finset.sum_congr rfl
  intro k _
  rw [transpose,transpose,rectangle_in _ hj k.isLt,rectangle_in _ k.isLt hi,mul_comm]

theorem pay_turn (h : Budget T) (area : Box n m T)
    (hn : Paid F input n T) (hm : Paid F input m T) (ha : Paid F input a T) :
    Paid F input (fun i => transpose (n i) (m i) (a i)) T := by
  have t := Fixed.var (F := F) (X := (ℕ × ℕ) × Grid F)
  have u := Fixed.var (F := F) (X := (((ℕ × ℕ) × Grid F) × ℕ) × ℕ)
  exact ((hn.pair hm).pair ha).seq (t.fst.snd.payRect t.fst.fst
    ((u.fst.fst.snd.get u.snd).get u.fst.snd) _ h area.flip)

theorem Shape.wide (h : Shape r m n q w y x z W T d ε)
    (hr : Paid F input r T) (hn : Paid F input n T) (hw : Paid F input w T)
    (hq : Paid F input q T) (hm : Paid F input m T)
    (ha : Paid F input a T) (hb : Paid F input b T) :
    Paid F input (fun i => Rect.multiply (a i) (b i) (n i) (q i) (m i)) T := by
  obtain ⟨mn,mq,qn⟩ := h.areas
  have b' := pay_turn h.budget mq.flip hq hm hb
  have a' := pay_turn h.budget qn.flip hn hq ha
  have u := h.multiply hr hm hw hq hn b' a'
  exact (pay_turn h.budget mn hm hn u).congr fun _ => flipped .. 

end NR15.Root.Bands
