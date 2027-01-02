import NR15.Matrix.Pad
import NR15.Matrix.Exponent

/-!
Multiply arrays with row count, inner dimension, and column count
bounded by independent fixed powers of a common *runtime* parameter.
The general integral exponent theorem and Recipe.implement are the
only ingredients for fast arithmetic.
-/
set_option autoImplicit false
namespace NR15.Rect
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {I : Type*} {F X : Type} [Field F] [DecidableEq F]
  {s : ℝ} {u n l m : I → ℕ} {T : I → ℝ} {input : I → X} {M N : I → Grid F}

def multiply (M N : Grid F) (n l m : ℕ) : Grid F :=
  rectangle n m (dot M N l)

omit [DecidableEq F] in
@[simp] theorem multiply_in {M N : Grid F} {n l m i j : ℕ} (hi : i < n) (hj : j < m) :
    multiply M N n l m i j = dot M N l i j :=
  rectangle_in _ hi hj

theorem TensorRule.pay_eval {q v h w R B : ℕ} (f : TensorRule F v h w R)
    (hq : 2 ≤ q) (hv : 0 < v) (hh : 0 < h) (hw : 0 < w)
    (vh : v*h ≤ B) (hw' : h*w ≤ B) (vw : v*w ≤ B)
    (hs : 0 ≤ s) (hb : (B:ℝ) ≤ (q:ℝ)^s) (hr : (R:ℝ) < (q:ℝ)^s)
    (pos : ∀ i, 0 < u i) (cap : ∀ i, (u i:ℝ) ^ s ≤ T i)
    (read : ∀ i, (u i:ℝ) ≤ T i)
    (hu : Paid F input u T) (hM : Paid F input M T) (hN : Paid F input N T) :
    Paid F input (fun i =>
      let d := Nat.clog q (u i)
      f.program.eval d ((v^d,h^d,w^d),M i,N i)) T := by
  obtain ⟨H,K,p,hp⟩ := f.compiled hv hh hw vh hw' vw
  obtain ⟨C,hC⟩ := runtime_clog hq hs hb hr H K
  have a := pay_sizes hu pos read hq v
  have b := pay_sizes hu pos read hq h
  have c := pay_sizes hu pos read hq w
  have dims := a.fst.snd.pair (b.fst.snd.pair c.fst.snd)
  refine ((dims.pair (hM.pair hN)).pair a.snd).seq ⟨p,C,?_⟩
  intro i
  let d := Nat.clog q (u i)
  let j : Packet F := ((v^d,h^d,w^d),M i,N i)
  obtain ⟨eq,time⟩ := hp (j,d) ⟨rfl,rfl,rfl⟩
  exact ⟨eq, (Nat.cast_le.mpr time).trans ((hC _ (pos i)).trans
    (mul_le_mul_of_nonneg_left (cap i) (by positivity)))⟩

/-- The exponent parameters are in the order (rows, columns, inner).
Both inputs and the answer are actual zero-extended arrays. -/
theorem pay_multiply {a b c : ℕ} (bound : U a b c < s)
    (pos : ∀ i, 0 < u i) (cap : ∀ i, (u i:ℝ)^s ≤ T i)
    (read : ∀ i, (u i:ℝ) ≤ T i)
    (an : ∀ i, n i ≤ u i^a) (bm : ∀ i, m i ≤ u i^b) (cl : ∀ i, l i ≤ u i^c)
    (hu : Paid F input u T) (hn : Paid F input n T) (hl : Paid F input l T)
    (hm : Paid F input m T) (hM : Paid F input M T) (hN : Paid F input N T) :
    Paid F input (fun i => multiply (M i) (N i) (n i) (l i) (m i)) T := by
  obtain ⟨q,R,hq,⟨f⟩,rank⟩ := TensorRule.from_exponents F bound
  have pair := (TensorRule.pairs (by positivity) (by positivity) (by positivity)).trans bound.le
  rw [max_le_iff,max_le_iff] at pair
  obtain ⟨ab,ac,cb⟩ := pair
  have h : 0 < q := by omega
  let B := max (q^a*q^b) (max (q^a*q^c) (q^c*q^b))
  have hb : (B:ℝ) ≤ (q:ℝ)^s := by
    unfold B
    rw [Nat.cast_max,Nat.cast_max,max_le_iff,max_le_iff]
    exact ⟨scale_bound hq ab,scale_bound hq ac,scale_bound hq cb⟩
  have hm' := pay_box hn hl hM pos cap ac an cl
  have hn' := pay_box hl hm hN pos cap cb cl bm
  have hv := f.pay_eval hq (by positivity) (by positivity) (by positivity)
    (show q^a*q^c ≤ B from le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..)) (le_max_left ..)
    ((show (0:ℝ) ≤ (a:ℝ)+b by positivity).trans ab) hb rank pos cap read hu hm' hn'
  apply (pay_box hn hm hv pos cap ab an bm).congr
  intro i
  apply rectangle_congr
  intro y z hy hz
  have p := pad_le hq (an i)
  have q' := pad_le hq (bm i)
  have k := pad_le hq (cl i)
  rw [f.correct (by positivity) (by positivity) (by positivity)
    _ _ ⟨rfl,rfl,rfl⟩ _ _ (hy.trans_le p) (hz.trans_le q')]
  exact padded_dot _ _ _ _ _ _ _ _ hy hz k

end NR15.Rect
