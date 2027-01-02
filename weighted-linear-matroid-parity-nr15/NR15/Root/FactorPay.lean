import NR15.Root.FactorCode
import NR15.Matrix.Dynamic

/-! Compile the base lookup, packing, singularity flag, inverse and
long product together in the NR53.Code model. -/
set_option autoImplicit false
namespace NR15.Root.FactorCode
open NR53
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {input : I → X} {v : I → Data F} {s ε : ℝ} {d : ℕ} {T x y : I → ℝ}
  {R n q : I → ℕ} {A : I → Grid F} {ids : I → Mem ℕ}

def run (v : Data F) : Output F := build v.1.2.1 v.1.2.2 v.2.1 v.2.2

theorem assemble (pos : 0 < ε)
    (hq : ∀ i, 0 < q i) (fit : ∀ i, q i ≤ n i)
    (area : ∀ i, (n i:ℝ) * q i ≤ T i)
    (square : ∀ i, (q i:ℝ)^(9/4+ε) ≤ T i)
    (pn : Paid F input n T) (pq : Paid F input q T)
    (pA : Paid F input A T) (pids : Paid F input ids T) :
    Paid F input (fun i => Elim.invert (q i) (Chart.minor (q i) (A i) (ids i) (ids i))) T ∧
      Paid F input (fun i => gather (n i) (q i) (A i) (ids i)) T ∧
      Paid F input (fun i => Chart.rightSide (q i) (n i) (A i) (ids i)) T := by
  have bud : Budget T := ((Budget.of_nat hq).pow
    (show (0:ℝ) ≤ 9/4+ε by positivity)).grow square
  have hn : ∀ i, 0 < n i := fun i => (hq i).trans_le (fit i)
  let V := (ℕ × ℕ) × Grid F × Mem ℕ
  let v : I → V := fun i => ((n i,q i),A i,ids i)
  have pair : Paid F input v T := (pn.pair pq).pair (pA.pair pids)
  have len := Fixed.var (F := F) (X := V)
  have c := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have row := c.fst.snd
  have col := c.snd
  have m := c.fst.fst.snd.snd
  have w := c.fst.fst.snd.fst
  have N := len.fst.fst
  have Q := len.fst.snd
  have pack : Paid F input (fun i => Chart.minor (q i) (A i) (ids i) (ids i)) T :=
    pair.seq (Q.payRect Q ((w.get (m.get row)).get (m.get col)) v bud
      (fun i => box_le (hn i) (hq i) (fit i) le_rfl (area i)))
  have fwd : Paid F input (fun i => gather (n i) (q i) (A i) (ids i)) T :=
    pair.seq (N.payRect Q ((w.get row).get (m.get col)) v bud
      (fun i => box_le (hn i) (hq i) le_rfl le_rfl (area i)))
  have back : Paid F input (fun i => Chart.rightSide (q i) (n i) (A i) (ids i)) T :=
    pair.seq (Q.payRect N ((w.get (m.get row)).get col) v bud
      (fun i => box_le (hq i) (hn i) le_rfl le_rfl (by rw [mul_comm]; exact area i)))
  have inv := (pq.pair pack).seq ((Elim.paid_invert (square_product F ε pos)
    (by linarith) q _ hq).mono square)
  exact ⟨inv,fwd,back⟩

theorem cover {z : I → ℝ} (pos : 0 < ε) (hr : ∀ i, 0 < R i)
    (row : Rect.Side R n x d) (column : Rect.Side R q y d)
    (exp : ∀ i, x i + y i ≤ z i)
    (cap : ∀ i, (R i:ℝ)^(z i + ε) ≤ T i) (i : I) :
    (n i:ℝ) ≤ T i ∧ (q i:ℝ) ≤ T i ∧ (n i:ℝ)*q i ≤ T i := by
  have p : (0:ℝ) < R i := by exact_mod_cast hr i
  have a : (1:ℝ) ≤ R i := by exact_mod_cast hr i
  have u := row.fit i
  have v := column.fit i
  have w : (R i:ℝ)^(x i) * (R i:ℝ)^(y i) ≤ T i := by
    rw [← Real.rpow_add p]
    exact (Real.rpow_le_rpow_of_exponent_le a ((exp i).trans (by linarith))).trans (cap i)
  exact ⟨u.trans ((le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow a (column.pos i))).trans w),
    v.trans ((le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow a (row.pos i))).trans w),
    (mul_le_mul u v (by positivity) (by positivity)).trans w⟩

theorem pay_build (pos : 0 < ε) (hr : ∀ i, 0 < R i)
    (hq : ∀ i, 0 < q i) (fit : ∀ i, q i ≤ n i)
    (row : Rect.Side R n x d) (column : Rect.Side R q y d)
    (log : ∀ i, (logFactor (R i):ℝ) ≤ T i)
    (square : ∀ i, (q i:ℝ)^(9/4+ε) ≤ T i)
    (cap : ∀ i, (R i:ℝ)^(U (x i) (y i) (y i) + ε) ≤ T i)
    (pR : Paid F input R T) (pn : Paid F input n T) (pq : Paid F input q T)
    (pA : Paid F input A T) (pids : Paid F input ids T) :
    Paid F input (fun i => build (n i) (q i) (A i) (ids i)) T := by
  have exp (i) : x i + y i ≤ U (x i) (y i) (y i) :=
    (le_max_left ..).trans (Rect.TensorRule.pairs (row.pos i) (column.pos i) (column.pos i))
  obtain ⟨inv,fwd,back⟩ := assemble pos hq fit
    (fun i => (cover pos hr row column exp cap i).2.2) square pn pq pA pids
  have prod := Rect.dynamic pos hr row column column cap log pR pn pq pq fwd inv.snd
  exact inv.pair (prod.pair back)

noncomputable def fee (ε x y : ℝ) (v : Data F) : ℝ :=
  ((v.1.1:ℝ)^(U x y y + ε) + (v.1.2.2:ℝ)^(9/4+ε)) + logFactor v.1.1

theorem paid (pos : 0 < ε)
    (hr : ∀ i, 0 < (v i).1.1)
    (hq : ∀ i, 0 < (v i).1.2.2)
    (fit : ∀ i, (v i).1.2.2 ≤ (v i).1.2.1)
    (row : Rect.Side (fun i => (v i).1.1) (fun i => (v i).1.2.1) x d)
    (column : Rect.Side (fun i => (v i).1.1) (fun i => (v i).1.2.2) y d) :
    Paid F v (fun i => run (v i)) (fun i => fee ε (x i) (y i) (v i)) := by
  let t := fun i => fee ε (x i) (y i) (v i)
  have inp := Paid.input (F := F) (a := v) (T := t)
  refine pay_build pos hr hq fit row column ?_ ?_ ?_ inp.fst.fst
    inp.fst.snd.fst inp.fst.snd.snd inp.snd.fst inp.snd.snd
  all_goals
    intro i
    unfold fee
    have p : 0 ≤ ((v i).1.1:ℝ)^(U (x i) (y i) (y i) + ε) := by positivity
    have u : 0 ≤ ((v i).1.2.2:ℝ)^(9/4+ε) := by positivity
    have w : 0 ≤ (logFactor (v i).1.1:ℝ) := by positivity
    linarith

end NR15.Root.FactorCode
