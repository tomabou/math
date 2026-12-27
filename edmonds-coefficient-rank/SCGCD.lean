import SCDivision
import SCInstances

/-!
# Reduced rational functions in dense buffers

The relation `Rep` permits any nonzero scalar multiple of a coprime pair.
Bézout reduction ensures that truncating back to the allowed height is
lossless. This also applies to zero numerators and constant polynomials.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar
open Polynomial
variable {K : Type} [Field K] {H D : ℕ}

abbrev emb (K : Type) [Field K] := algebraMap K[X] (Aux K)

theorem emb_inj (K : Type) [Field K] : Function.Injective (emb K) :=
  IsFractionRing.injective _ _

theorem emb_nz {a : K[X]} (h : a ≠ 0) : emb K a ≠ 0 := (map_ne_zero_iff _ (emb_inj K)).mpr h

def value (p : Fraction K H) : Aux K := emb K (poly p.1) / emb K (poly p.2)

structure Rep (x : Aux K) (p : Fraction K H) : Prop where
  nz : poly p.2 ≠ 0
  cop : IsCoprime (poly p.1) (poly p.2)
  eval : value p = x

variable {x y : Aux K} {p q : Fraction K H}

theorem Rep.bound (h : Rep x p) : ht x ≤ H :=
  ht_aux_le.mpr ⟨_,_,h.nz,poly_bound _,poly_bound _,h.eval⟩

theorem Rep.minimal (hp : Rep x p) (h : ht x ≤ D) :
    (poly p.1).natDegree ≤ D ∧ (poly p.2).natDegree ≤ D := by
  obtain ⟨a,b,hb,ha,hb',eq⟩ := ht_aux_le.mp h
  have cross : poly p.1 * b = a * poly p.2 := by
    apply emb_inj K
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (emb_nz hp.nz) (emb_nz hb)).mp (hp.eval.trans eq.symm)
  have hd : poly p.2 ∣ b :=
    hp.cop.symm.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_left _ _)
  have hn : poly p.1 ∣ a :=
    hp.cop.dvd_of_dvd_mul_right (by rw [← cross]; exact dvd_mul_right _ _)
  refine ⟨?_,(natDegree_le_of_dvd hd hb).trans hb'⟩
  by_cases hz : a = 0
  · have h0 : poly p.1 = 0 := (mul_eq_zero.mp (cross.trans (by rw [hz,zero_mul]))).resolve_right hb
    simp [h0]
  exact (natDegree_le_of_dvd hn hz).trans ha

theorem rep_reduce (h : poly p.2 ≠ 0) : Rep (value p) (reduce p) := by
  obtain ⟨hg,ea,eb,hcop⟩ := reduce_spec p h
  have hn : poly (reduce p).2 ≠ 0 := fun hz => h (eb.symm.trans (by rw [hz,mul_zero]))
  refine ⟨hn,hcop,?_⟩
  unfold value
  rw [← ea,← eb,map_mul,map_mul,mul_div_mul_left _ _ (emb_nz hg)]

theorem rep_exists (h : ht x ≤ H) : ∃ p : Fraction K H, Rep x p := by
  obtain ⟨a,b,hb,ha,hb',eq⟩ := ht_aux_le.mp h
  let p : Fraction K H := (buf H a,buf H b)
  have h0 : poly p.2 ≠ 0 := by simpa only [p,poly_buf hb'] using hb
  have ev : value p = x := by simpa only [p,value,poly_buf ha,poly_buf hb',emb] using eq
  exact ⟨reduce p,ev ▸ rep_reduce h0⟩

/-- Change the common capacity by individual coefficient reads. -/
def resize (H : ℕ) (r : Fraction K D) : Fraction K H :=
  (buf H (poly r.1),buf H (poly r.2))

def normalize (H : ℕ) (r : Fraction K D) : Fraction K H := resize H (reduce r)

theorem rep_normalize {r : Fraction K D} (hn : poly r.2 ≠ 0) (eq : value r = x)
    (h : ht x ≤ H) : Rep x (normalize H r) := by
  have hr : Rep x (reduce r) := eq ▸ rep_reduce hn
  obtain ⟨ha,hb⟩ := hr.minimal h
  constructor
  · simpa only [normalize,resize,poly_buf hb] using hr.nz
  · simpa only [normalize,resize,poly_buf ha,poly_buf hb] using hr.cop
  · simpa only [normalize,resize,value,poly_buf ha,poly_buf hb] using hr.eval

def opConst (H : ℕ) (x : K) : Fraction K H := (buf H (C x),buf H 1)
def opZero (K : Type) [Field K] (H : ℕ) : Fraction K H := opConst H 0
def opOne (K : Type) [Field K] (H : ℕ) : Fraction K H := opConst H 1
def opPower (K : Type) [Field K] (H i : ℕ) : Fraction K H := (buf H (X^i),buf H 1)

theorem rep_polynomial {a : K[X]} (ha : a.natDegree ≤ H) :
    Rep (emb K a) (buf H a,buf H 1) := by
  have h1 : (1 : K[X]).natDegree ≤ H := by simp
  constructor
  · simp [poly_buf h1]
  · simp only [poly_buf ha,poly_buf h1]
    exact isCoprime_one_right
  · simp [value,poly_buf ha,poly_buf h1]

theorem rep_const (H : ℕ) (x : K) : Rep (constants K x) (opConst H x) :=
  rep_polynomial (by simp)

theorem rep_zero (K : Type) [Field K] (H : ℕ) : Rep 0 (opZero K H) := by
  simpa only [map_zero,opZero] using rep_const H (0 : K)

theorem rep_one (K : Type) [Field K] (H : ℕ) : Rep 1 (opOne K H) := by
  simpa only [map_one,opOne] using rep_const H (1 : K)

theorem rep_power (K : Type) [Field K] {i H : ℕ} (hi : i ≤ H) :
    Rep (algebraMap K[X] (Aux K) (X^i)) (opPower K H i) :=
  rep_polynomial (by simpa using hi)

def opIsZero (p : Fraction K H) : Bool := decide (tailCount p.1 0 = 0)

theorem rep_isZero (h : Rep x p) : opIsZero p = true ↔ x = 0 := by
  rw [opIsZero,decide_eq_true_eq,tail_zero,← h.eval,value,div_eq_zero_iff,
    or_iff_left (emb_nz h.nz),map_eq_zero_iff _ (emb_inj K)]

def opNeg (p : Fraction K H) : Fraction K H := (-p.1,p.2)

theorem rep_neg (h : Rep x p) : Rep (-x) (opNeg p) := by
  refine ⟨h.nz,?_,?_⟩
  · simpa only [opNeg,poly_neg] using h.cop.neg_left
  · simp only [opNeg,value,poly_neg,map_neg,neg_div,← h.eval]

def opInv (p : Fraction K H) : Fraction K H :=
  if opIsZero p then opZero K H else (p.2,p.1)

theorem rep_inv (h : Rep x p) : Rep x⁻¹ (opInv p) := by
  rw [opInv]
  split
  next hz =>
    rw [(rep_isZero h).mp hz,inv_zero]
    exact rep_zero _ _
  next hz =>
    have hn : poly p.1 ≠ 0 := by simpa only [opIsZero,decide_eq_true_eq,tail_zero] using hz
    exact ⟨hn,h.cop.symm,by rw [← h.eval,value,value,inv_div]⟩

def rawAdd (t : Fraction K H × Fraction K H) : Fraction K (H+H) :=
  (product (H+H) t.1.1 t.2.2 + product (H+H) t.1.2 t.2.1,
    product (H+H) t.1.2 t.2.2)

def opAdd (t : Fraction K H × Fraction K H) : Fraction K H := normalize H (rawAdd t)

theorem rep_add (hp : Rep x p) (hq : Rep y q) (h : ht (x+y) ≤ H) :
    Rep (x+y) (opAdd (p,q)) := by
  refine rep_normalize ?_ ?_ h
  · simpa only [rawAdd,poly_product] using mul_ne_zero hp.nz hq.nz
  · simp only [value,rawAdd,poly_add,poly_product,map_add,map_mul,← hp.eval,← hq.eval]
    rw [div_add_div _ _ (emb_nz hp.nz) (emb_nz hq.nz)]

def opSub (t : Fraction K H × Fraction K H) : Fraction K H := opAdd (t.1,opNeg t.2)

theorem rep_sub (hp : Rep x p) (hq : Rep y q) (h : ht (x-y) ≤ H) :
    Rep (x-y) (opSub (p,q)) := by
  rw [sub_eq_add_neg] at h ⊢
  exact rep_add hp (rep_neg hq) h

def rawMul (t : Fraction K H × Fraction K H) : Fraction K (H+H) :=
  (product (H+H) t.1.1 t.2.1,product (H+H) t.1.2 t.2.2)

def opMul (t : Fraction K H × Fraction K H) : Fraction K H := normalize H (rawMul t)

theorem rep_mul (hp : Rep x p) (hq : Rep y q) (h : ht (x*y) ≤ H) :
    Rep (x*y) (opMul (p,q)) := by
  refine rep_normalize ?_ ?_ h
  · simpa only [rawMul,poly_product] using mul_ne_zero hp.nz hq.nz
  · simp only [value,rawMul,poly_product,map_mul,← hp.eval,← hq.eval,div_mul_div_comm]

def opDiv (t : Fraction K H × Fraction K H) : Fraction K H := opMul (t.1,opInv t.2)

theorem rep_div (hp : Rep x p) (hq : Rep y q) (h : ht (x/y) ≤ H) :
    Rep (x/y) (opDiv (p,q)) := by
  rw [div_eq_mul_inv] at h ⊢
  exact rep_mul hp (rep_inv hq) h

end BoundedRank.Scalar
