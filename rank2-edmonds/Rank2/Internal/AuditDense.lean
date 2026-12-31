import Rank2.Internal.AuditTrace
import Rank2.Pencil
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A different input representation. With all (m+1) coefficient
matrices supplied as independent dense tables, every exact deterministic
program must inspect at least (m+1)np entries on one input, even when
the nonconstant coefficients are promised to have rank at most one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open MvPolynomial

abbrev Buffers (n p m : ℕ) : Wire := Table (Fin (m+1)) (Rect n p)
abbrev Slot (n p m : ℕ) := Fin (m+1) × Fin n × Fin p

variable {n p m : ℕ} {K : Type} [Field K]

def symbol (a : Buffers n p m K) : Matrix (Fin n) (Fin p) (Pol m K) :=
  Matrix.of fun i j => C (a 0 i j) + ∑ k : Fin m, X k * C (a k.succ i j)

def Promise (r : ℕ) (a : Buffers n p m K) : Prop :=
  ∀ k : Fin m, (Matrix.of (a k.succ)).rank ≤ r

def unitEntry (d : Slot n p m) : Buffers n p m K :=
  fun k i j => if (k,i,j) = d then 1 else 0

theorem sparse (d : Slot n p m) : Promise 1 (unitEntry (K := K) d) := by
  intro k
  let U : Matrix (Fin n) Unit K := Matrix.of fun i _ =>
    if k.succ = d.1 ∧ i = d.2.1 then 1 else 0
  let V : Matrix Unit (Fin p) K := Matrix.of fun _ j => if j = d.2.2 then 1 else 0
  have he : Matrix.of (unitEntry (K := K) d k.succ) = U * V := by
    ext i j
    simp only [U,V,unitEntry,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_unique,Prod.ext_iff]
    split_ifs <;> simp_all
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

theorem positive (d : Slot n p m) :
    1 ≤ fracRank (symbol (unitEntry (K := K) d)) := by
  apply minor_le_fracRank (i := fun _ : Fin 1 => d.2.1) (j := fun _ => d.2.2)
  rw [Matrix.det_unique,Matrix.submatrix_apply]
  rcases d with ⟨k,i,j⟩
  cases k using Fin.cases with
  | zero => simp [symbol,unitEntry]
  | succ k => simp [symbol,unitEntry,Ne.symm (Fin.succ_ne_zero k),X_ne_zero]

theorem origin (n p m : ℕ) : Promise 1 (0 : Buffers n p m K) ∧
    fracRank (symbol (0 : Buffers n p m K)) = 0 := by
  constructor
  · intro k
    change (0 : Matrix (Fin n) (Fin p) K).rank ≤ _
    rw [Matrix.rank_zero]
    exact Nat.zero_le _
  have hz : symbol (0 : Buffers n p m K) = 0 := by ext; simp [symbol]
  rw [hz,fracRank,Matrix.map_zero _ (map_zero _),Matrix.rank_zero]

def size (n p m : ℕ) := Fintype.card (Slot n p m)

def idx (n p m : ℕ) : Slot n p m ≃ Fin (size n p m) := Fintype.equivFin _

def grid (n p m : ℕ) : Buffers n p m (Fin (size n p m)) :=
  fun k i j => idx n p m (k,i,j)

def registers (a : Buffers n p m K) : Fin (size n p m) → K := fun t =>
  let q := (idx n p m).symm t
  a q.1 q.2.1 q.2.2

omit [Field K] in
theorem grid_ok (a : Buffers n p m K) :
    relabel (registers a) (Buffers n p m) (grid n p m) = a := by
  simp [Buffers,Rect,Mat,relabel,grid,registers]

variable [DecidableEq K]

/-- Lower bound on the **all-zero** input. In particular the bound applies
to every program correct on the larger rank-at-most-two promise. -/
theorem lower (q : Code (Buffers n p m) Index) (h : K → ℕ)
    (hq : ∀ a : Buffers n p m K, Promise 1 a → (q.run h a).val = fracRank (symbol a)) :
    (m+1)*n*p ≤ (q.run h (0 : Buffers n p m K)).work := by
  let t : Tree (Addr ℕ) (size n p m) := compile q _ (grid n p m)
  have ht (a : Buffers n p m K) : Within (t.run h (registers a)) (q.run h a) := by
    have hh := compile_sound q h _ (registers a) (grid n p m)
    rwa [grid_ok] at hh
  let z : Buffers n p m K := 0
  have h0 : (t.run h (registers z)).val = 0 :=
    (ht z).1.trans ((hq z (origin n p m).1).trans (origin n p m).2)
  have hs : size n p m = (m+1)*n*p := by simp [size,Slot,mul_assoc]
  rw [← hs]
  refine le_trans ?_ (ht z).2.1
  apply Tree.sensitive
  intro i
  let d := (idx n p m).symm i
  let a := unitEntry (K := K) d
  refine ⟨registers a,?_,?_⟩
  · intro j hj
    have he : (idx n p m).symm j ≠ d := fun e => hj ((idx _ _ _).symm.injective e)
    simp [a,registers,unitEntry,he,z]
  rw [(ht a).1,hq a (sparse d),h0]
  exact Nat.ne_of_gt (positive d)

theorem rank_two_lower (q : Code (Buffers n p m) Index) (h : K → ℕ)
    (hq : ∀ a : Buffers n p m K, Promise 2 a → (q.run h a).val = fracRank (symbol a)) :
    (m+1)*n*p ≤ (q.run h (0 : Buffers n p m K)).work :=
  lower q h (fun a ha => hq a (fun k => (ha k).trans (by decide)))

/-- Along square instances with k variables, even a dimension-specific
family of programs exceeds C k^s on the origin, for arbitrarily large k. -/
theorem outgrows (h : K → ℕ) (q : ∀ k, Code (Buffers k k k) Index)
    (hq : ∀ k, ∀ a : Buffers k k k K, Promise 2 a →
      ((q k).run h a).val = fracRank (symbol a))
    {s C : ℝ} (hs : s < 3) (hC : 0 ≤ C) (k₀ : ℕ) :
    ∃ k ≥ k₀, C * (k:ℝ)^s < (((q k).run h (0 : Buffers k k k K)).work:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (k₀:ℝ) (C ^ ((3:ℝ)-s)⁻¹))
  have h₀ := (max_lt_iff.mp hk).1
  have hk' : (0:ℝ) < k := (Nat.cast_nonneg k₀).trans_lt h₀
  have he : C < (k:ℝ)^((3:ℝ)-s) := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hC _) (max_lt_iff.mp hk).2
      (sub_pos.mpr hs)
    rwa [Real.rpow_inv_rpow hC (sub_pos.mpr hs).ne'] at hh
  rw [Real.rpow_sub hk',lt_div_iff₀ (Real.rpow_pos_of_pos hk' s)] at he
  refine ⟨k,by exact_mod_cast h₀.le,he.trans_le ?_⟩
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hh : k^3 ≤ (k+1)*k*k := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr (hh.trans (rank_two_lower (q k) h (hq k)))

end Rank2.Audit.Dense
