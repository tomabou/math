module

public import Delta.Root

/-!
Identification with the auxiliary leaves of §3. The determinant agrees
at every partial state, including singular states and characteristic two.
No inverse of the input matrix is involved.
-/
@[expose] public section

namespace Delta
namespace Attached
open Matrix Finset Sum Polynomial
noncomputable section

variable {R I : Type*} [CommRing R] [DecidableEq I] [Fintype I]

/-- Exchange the real and auxiliary coordinates on the twisted subset.
The change of columns and the upper-left pivot have the same determinant. -/
private theorem exchange [IsDomain R] (P Q V U Z : Matrix I I R)
    (hp : P*P = P) (hs : P+Q = 1) (hv : Q+P*V = V) :
    (fromBlocks (Q + P*V*P) (P*V*Q-P) (U*P) (U*Q+Z)).det = (U+Z*V).det := by
  have hs' : Q+P = 1 := by rw [add_comm,hs]
  have eq : Q = 1-P := by rw [← hs,add_sub_cancel_left]
  have hpq : P*Q = 0 := by rw [eq,mul_sub,hp,Matrix.mul_one,sub_self]
  have hqp : Q*P = 0 := by rw [eq,sub_mul,hp,Matrix.one_mul,sub_self]
  have hq : Q*Q = Q := by
    conv_lhs => lhs; rw [eq]
    rw [sub_mul,hpq,Matrix.one_mul,sub_zero]
  let D := Q-P
  have hd : D*D = 1 := by
    simp [D,sub_mul,mul_sub,hp,hq,hpq,hqp,hs']
  let T := fromBlocks Q P P Q
  let one : Matrix I I R := 1
  have ht : T.det = D.det := by
    have he : fromBlocks one (-one) 0 one * (T * fromBlocks one one 0 one) =
        fromBlocks D 0 P one := by
      simp [one,T,D,fromBlocks_multiply,hs,hs',sub_eq_add_neg]
    have g := congrArg Matrix.det he
    rwa [det_mul,det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,
      show one = 1 from rfl,det_one,one_mul,one_mul,mul_one,mul_one] at g
  have hd' : D.det ≠ 0 := by
    intro h
    have g := congrArg Matrix.det hd
    simp [det_mul,h] at g
  let A := fromBlocks (Q + P*V*P) (P*V*Q-P) (U*P) (U*Q+Z)
  have hA : A*T = fromBlocks D (P*V) (Z*P) (U+Z*Q) := by
    unfold A T
    rw [fromBlocks_multiply]
    congr 1
    · simp [D,add_mul,sub_mul,Matrix.mul_assoc,hp,hq,hpq,hqp]
      exact (sub_eq_add_neg _ _).symm
    · simp only [add_mul,sub_mul,Matrix.mul_assoc,hp,hq,hpq,hqp,zero_add,sub_zero]
      rw [← mul_add,← mul_add,hs,Matrix.mul_one]
    · simp [add_mul,Matrix.mul_assoc,hpq,hqp]
    · simp only [add_mul,Matrix.mul_assoc,hp,hq]
      rw [← add_assoc,← mul_add,hs,Matrix.mul_one]
  have he : fromBlocks one 0 (Z*P) one * (A*T) = fromBlocks D (P*V) 0 (U+Z*V) := by
    rw [hA,fromBlocks_multiply]
    have e : P*(P*V) = P*V := by rw [← Matrix.mul_assoc,hp]
    simp only [one,Matrix.one_mul,Matrix.zero_mul,add_zero,Matrix.mul_assoc,e]
    congr 1
    · simp [D,mul_sub,hpq,hp]
    · have a := congrArg (Z * ·) hv
      rw [mul_add] at a
      rw [← a]
      abel
  have g := congrArg Matrix.det he
  rw [det_mul,det_mul,ht,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,show one = 1 from rfl,
    det_one,one_mul,one_mul,mul_comm _ D.det] at g
  exact mul_left_cancel₀ hd' g

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- Auxiliary coordinates first, visible coordinates second. The unused
auxiliary rows are identity rows. At a twisted index i the visible vertex
is a leaf with entry 1 in auxiliary column i, and the reverse entry is -1.
The two row alternatives are chosen independently of the fixed rows. -/
def padded (S : Finset (Pair E)) (A Y : Matrix (Pair E) (Pair E) R) (σ : E → Mode) :=
  let idM : Matrix (Pair E) (Pair E) R := 1
  let aa := Matrix.of fun i j => if i ∈ S then (if j ∈ S then A i j else 0) else idM i j
  let ab := Matrix.of fun i j => if i ∈ S then (if j ∈ S then -idM i j else A i j) else 0
  let ba := Matrix.of fun i j => if i ∈ S then idM i j else (if j ∈ S then A i j else 0)
  let bb := Matrix.of fun i j => if i ∈ S then 0 else (if j ∈ S then 0 else A i j)
  fromBlocks aa ab (pick ba 0 σ) (pick bb Y σ)

/-- Only the actual auxiliary coordinates are retained in the determinant. -/
def det (S : Finset (Pair E)) (A Y : Matrix (Pair E) (Pair E) R) (σ : E → Mode) :=
  (principal (padded S A Y σ) (S.disjSum univ)).det

private theorem trim (S : Finset (Pair E)) (A Y : Matrix (Pair E) (Pair E) R) (σ : E → Mode) :
    det S A Y σ = (padded S A Y σ).det := by
  have h (i) (hi : i ∉ S.disjSum (univ : Finset (Pair E))) (j) :
      padded S A Y σ i j = 1 * (1 : Matrix _ _ R) i j := by
    rcases i with i|i
    · simp at hi
      cases j <;> simp [padded,hi,Matrix.one_apply]
    · simp at hi
  rw [det_mask _ _ 1 h,one_pow,mul_one]
  rfl

theorem identify [IsDomain R] (S : Finset (Pair E)) (A Y H V : Matrix (Pair E) (Pair E) R)
    (σ : E → Mode) (hu : ∀ i j, H i j = if i ∈ S then (1 : Matrix _ _ R) i j else A i j)
    (hv : ∀ i j, V i j = if i ∈ S then A i j else (1 : Matrix _ _ R) i j) :
    det S A Y σ = (pick H (Y*V) σ).det := by
  let P := diagonal fun i => if i ∈ S then (1 : R) else 0
  let Q := diagonal fun i => if i ∈ S then (0 : R) else 1
  let U := pick H 0 σ
  let Z := pick 0 Y σ
  have hp : P*P = P := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P,diagonal_apply,hi]
    exact fun hj h => hj (h ▸ hi)
  have hs : P+Q = 1 := by
    ext i j
    by_cases hi : i ∈ S <;> simp [P,Q,diagonal_apply,Matrix.one_apply,hi]
  have hv' : Q+P*V = V := by
    ext i j
    by_cases hi : i ∈ S <;> simp [Q,P,diagonal_apply,diagonal_mul,hv,hi,Matrix.one_apply]
  have he : padded S A Y σ = fromBlocks (Q + P*V*P) (P*V*Q-P) (U*P) (U*Q+Z) := by
    unfold padded
    dsimp only
    congr 1
    · ext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [P,Q,diagonal_mul,mul_diagonal,diagonal_apply,hv,hi,hj,Matrix.one_apply]
    · ext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [P,Q,diagonal_mul,mul_diagonal,diagonal_apply,hv,hi,hj,Matrix.one_apply]
      rw [ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi)),sub_zero]
    · ext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> cases h : σ (key i) <;>
        simp [U,P,mul_diagonal,pick,h,hu,hi,hj,Matrix.one_apply] <;>
        exact fun e => hj (e ▸ hi)
    · ext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> cases h : σ (key i) <;>
        simp [U,Z,Q,mul_diagonal,pick,h,hu,hi,hj,Matrix.one_apply] <;>
        exact fun e => hj (e ▸ hi)
  rw [trim,he,exchange P Q V U Z hp hs hv']
  congr 1
  unfold U Z
  rw [pick_mul,Matrix.zero_mul]
  ext i j
  cases h : σ (key i) <;> simp [pick,h]

end
end Attached

namespace Input
noncomputable section
open Matrix Sum Polynomial
variable {E K : Type*} [Fintype E] [DecidableEq E] [Field K] (I : Input E K)

/-- Dσ as defined with the actual auxiliary leaf set from the input.
Twists here are the two twists after the signed change of variables. -/
def attachedDet (α : E → K) (σ : E → Mode) : K[X] :=
  Attached.det ((I.decode I.S).disjSum (I.decode I.T))
    ((fromBlocks I.A 0 0 I.B).map C)
    (cross 1 (I.mono α)) σ

theorem attachedDet_eq (α : E → K) (σ : E → Mode) : I.attachedDet α σ = I.D α σ := by
  unfold attachedDet
  rw [Attached.identify _ _ _ (I.high.map C) (I.lowRows.map C),cross_mul]
  · rfl
  · rintro (i|i) (j|j) <;>
      simp [high,side,of_apply,Matrix.one_apply,apply_ite (C : K →+* K[X])]
  · rintro (i|i) (j|j) <;>
      simp [lowRows,mate,of_apply,Matrix.one_apply,apply_ite (C : K →+* K[X])]

end
end Input
end Delta
