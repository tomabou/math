import Rank2.Internal.ValueParity

/-! A signed, ordered full minor for a matrix whose other rows and columns
vanish. This includes a nonsingular square matrix, the empty case, and an
arbitrarily positioned nonsingular block padded with zero rows and columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim Code Run

variable {I J K : Type} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    [Field K] {w N H b r : ℕ}

structure Ordered (A : Matrix I J K) (i : Fin r ↪ I) (j : Fin r ↪ J) : Prop where
  rows : StrictMono i
  cols : StrictMono j
  outsideRows : ∀ a ∉ Set.range i, ∀ b, A a b = 0
  outsideCols : ∀ b ∉ Set.range j, ∀ a, A a b = 0
  nz : (A.submatrix i j).det ≠ 0

abbrev Numerical (I J : Type) := Code (Mat I J) Scalar

def correctSigns : Code (Cargo I J) Scalar :=
  .mul (.seq (.seq .fst .fst) parity) (.mul (.seq (.seq .fst .snd) parity) .snd)

theorem sign_height (g : Gauge K) (u : ℤˣ) (x : K) (hx : height g x ≤ b) :
    height g (((u : ℤ) : K) * x) ≤ b+2 := by
  obtain ⟨d,hd⟩ := Fits.of_height hx
  simpa only [zero_add] using ((unit_fits g u).mul hd).height_le

theorem correctSigns_ok [DecidableEq K] (g : Gauge K) (x : Cargo I J K)
    (hx : height g x.2 ≤ b) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    Meets (correctSigns.run (height g) x)
      (((orientation x.1.1 : ℤ) : K) * (((orientation x.1.2 : ℤ) : K) * x.2))
      (4+40*(N*N)) (b+4) := by
  have hr : Meets ((Code.fst.seq .fst : Code (Cargo I J) _).run (height g) x)
      x.1.1 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((Code.fst.seq .snd : Code (Cargo I J) _).run (height g) x)
      x.1.2 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hd : Meets ((Code.snd : Code (Cargo I J) _).run (height g) x)
      x.2 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ := seq_meets hr (parity_ok g x.1.1)
  have h₂ := seq_meets hc (parity_ok g x.1.2)
  have hv := sign_height g (orientation x.1.2) x.2 hx
  have hw := sign_height g (orientation x.1.1) _ hv
  have ha := op_meets .mul h₂ hd (show max 0 2 ≤ b+2 by omega) (Nat.zero_le _) hv
  have hb := op_meets .mul h₁ ha (show max 0 2 ≤ b+4 by omega) (by omega) hw
  exact hb.weaken (by
    have hi' := Nat.mul_le_mul hi hi
    have hj' := Nat.mul_le_mul hj hj
    simp only [Arith.cost]
    omega) le_rfl

def Evaluates (q : Numerical I J) (w N H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ) (A : Matrix I J K)
    {r : ℕ} {i : Fin r ↪ I} {j : Fin r ↪ J}, Small g b A → Ordered A i j →
    Meets (q.run (height g) A) (A.submatrix i j).det w (limit N b H)

theorem evaluates {q : Carry I J} (hq : Chosen q w N H)
    (hn : 0 < N) (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    Evaluates (q.seq correctSigns) (w+44*(N*N)) N H := by
  intro K _ _ g b A s i j ha ho
  obtain ⟨r,f,e,x,y,hm,hr,hd,hx,hy⟩ := hq K g b A ha
  have he := in_order ho.rows ho.cols ho.outsideRows ho.outsideCols ho.nz hr hd hx hy
  rw [he]
  have hb : b ≤ uBound N (b+2) := by unfold uBound schurH; omega
  have hh := determinant_bound (ha.mono hb) hi f e
  have hc := correctSigns_ok g ((x,y),(A.submatrix f e).det) hh hi hj
  exact (seq_meets hm hc).weaken (by have : 0 < N*N := Nat.mul_pos hn hn; omega)
    (by unfold limit peakBound mergeBound; omega)

def Speed (s : ℝ) : Prop :=
  ∃ (C : ℕ) (D : ℝ), 0 < D ∧ ∀ (n : ℕ), 0 < n →
    ∀ (I J : Type) [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J],
    Fintype.card I ≤ n → Fintype.card J ≤ n →
    ∃ (q : Numerical I J) (w : ℕ), Evaluates q w (4*n) (C*(4*n)) ∧ (w:ℝ) ≤ D * (n:ℝ)^s

theorem speed_of_square {s : ℝ} (hs : 2 < s) (hm : MM.Speed 1 1 1 s) : Speed s := by
  obtain ⟨C,w,hc,hw⟩ := Elim.table hm
  obtain ⟨D,hD,hd⟩ := recurrence_bound hs hw
  refine ⟨C,2*D*(2:ℝ)^s + 1040,by positivity,?_⟩
  intro n hn I J _ _ _ _ hi hj
  let t := Nat.log 2 n + 1
  have hlo : n ≤ 2^t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hhi : 2^t ≤ 2*n := by
    unfold t
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  obtain ⟨T,ft,ht,p,hp⟩ := powers hc t
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le ((hi.trans hlo).trans ht.ge)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le ((hj.trans hlo).trans ht.ge)
  have hN : 2^t ≤ 4*n := by omega
  have hn' : 0 < 4*n := by omega
  have ha := strip_ok u v (hp _ hN) hn' (by omega)
  refine ⟨_,_,evaluates ha hn' (by omega) (by omega),?_⟩
  have ht' : ((2:ℝ)^t)^s ≤ ((2:ℝ)*n)^s :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at ht'
  push_cast
  linarith [(hd t).trans (mul_le_mul_of_nonneg_left ht' hD.le), Elim.square_le hn hs.le]

end Rank2.Value
