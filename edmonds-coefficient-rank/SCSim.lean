import SCArithmetic
import ModelPoly

/-!
# Uniform simulation cost for the auxiliary field

The field is K(X). Each primitive below is a program over K. Products
and cross-products first use double capacity. The Euclidean algorithm
then reduces the pair before resizing it to the original capacity.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar

/-- A common polynomial allowance for a scalar instruction at capacity H. -/
def simCost (H : ℕ) := 100000*(H+H+2)^5

theorem simCost_poly {X : Type} {s H : X → ℕ} (h : PBound s H) :
    PBound s (fun x => simCost (H x)) :=
  (PBound.const 100000).mul (((h.add h).add (.const 2)).pow 5)

theorem simCost_pos (H : ℕ) : 1 ≤ simCost H := by
  unfold simCost
  ring_nf
  omega

local instance (K : Type) [Field K] : Height K := trivialHeight K

open Total Polynomial

variable (K : Type) [Field K] (H : ℕ)

private def ones (X : Type) [Carrier K X] :
    Total K (fun _ : X => buf H (1 : K[X])) (80*(H+2)) := by
  let p := (Cert.num (F := K) (P := fun _ : X => True) 0).pair Cert.one
  refine ((feed p (Dense.mono K H)).congr ?_).weaken (by ring_nf; omega)
  intro _ _
  simp [monomial_zero_left]

private def constantBuf : Total K (@opConst K _ H) (200*(H+2)) := by
  let z := arg K K
  let p := feed ((Cert.num 0).pair z) (Dense.mono K H)
  refine ((p.pair (ones K H K)).congr ?_).weaken (by ring_nf; omega)
  intro _ _
  simp [opConst,monomial_zero_left]

private def zeroBuf (X : Type) [Carrier K X] :
    Total K (fun _ : X => opZero K H) (220*(H+2)) :=
  (feed Cert.zero (constantBuf K H)).weaken (by ring_nf; omega)

private def isZeroBuf : Total K (@opIsZero K _ H) (100*(H+2)) := by
  let z := arg K (Fraction K H)
  exact ((feed (z.fst.pair (Cert.num 0)) (Dense.tail K H)).eqN (Cert.num 0)).weaken
    (by ring_nf; omega)

private def negBuf : Total K (@opNeg K _ H) (80*(H+2)) := by
  let z := arg K (Fraction K H)
  exact ((feed z.fst (Dense.negate K H)).pair z.snd).weaken (by ring_nf; omega)

private def invBuf : Total K (@opInv K _ H) (400*(H+2)) := by
  let z := arg K (Fraction K H)
  exact (choose (isZeroBuf K H) (zeroBuf K H _) (z.snd.pair z.fst)).weaken
    (by ring_nf; omega)

private def addBuf : Total K (@opAdd K _ H) (80000*(H+H+2)^5) := by
  let z := arg K (Fraction K H × Fraction K H)
  let mul := Dense.times K H (H+H) le_rfl
  let l := feed (z.fst.fst.pair z.snd.snd) mul
  let r := feed (z.fst.snd.pair z.snd.fst) mul
  let a := feed (l.pair r) (Dense.plus K (H+H))
  let b := feed (z.fst.snd.pair z.snd.snd) mul
  exact (feed (a.pair b) (Dense.norm K H)).weaken (by ring_nf; omega)

private def mulBuf : Total K (@opMul K _ H) (80000*(H+H+2)^5) := by
  let z := arg K (Fraction K H × Fraction K H)
  let mul := Dense.times K H (H+H) le_rfl
  let a := feed (z.fst.fst.pair z.snd.fst) mul
  let b := feed (z.fst.snd.pair z.snd.snd) mul
  exact (feed (a.pair b) (Dense.norm K H)).weaken (by ring_nf; omega)

def certZero : Total K (fun _ : Unit => opZero K H) (simCost H) :=
  (zeroBuf K H Unit).weaken (by unfold simCost; ring_nf; omega)

def certOne : Total K (fun _ : Unit => opOne K H) (simCost H) :=
  (feed Cert.one (constantBuf K H)).weaken (by unfold simCost; ring_nf; omega)

def certConst : Total K (@opConst K _ H) (simCost H) :=
  (constantBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certPower : Total K (opPower K H) (simCost H) := by
  let z := arg K ℕ
  let num := feed (z.pair Cert.one) (Dense.mono K H)
  refine ((num.pair (ones K H ℕ)).congr ?_).weaken (by unfold simCost; ring_nf; omega)
  intro i _
  simp [opPower,X_pow_eq_monomial]

def certIsZero : Total K (@opIsZero K _ H) (simCost H) :=
  (isZeroBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certNeg : Total K (@opNeg K _ H) (simCost H) :=
  (negBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certInv : Total K (@opInv K _ H) (simCost H) :=
  (invBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certAdd : Total K (@opAdd K _ H) (simCost H) :=
  (addBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certMul : Total K (@opMul K _ H) (simCost H) :=
  (mulBuf K H).weaken (by unfold simCost; ring_nf; omega)

def certSub : Total K (@opSub K _ H) (simCost H) := by
  let z := arg K (Fraction K H × Fraction K H)
  let p := z.fst.pair (feed z.snd (negBuf K H))
  exact (feed p (addBuf K H)).weaken (by unfold simCost; ring_nf; omega)

def certDiv : Total K (@opDiv K _ H) (simCost H) := by
  let z := arg K (Fraction K H × Fraction K H)
  let p := z.fst.pair (feed z.snd (invBuf K H))
  exact (feed p (mulBuf K H)).weaken (by unfold simCost; ring_nf; omega)

end BoundedRank.Scalar
