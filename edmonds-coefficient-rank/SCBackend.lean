import SCSim

/-!
# Certified execution of the auxiliary field over its base field

Each implementation is the code component of a proved total certificate.
The input to a primitive is always a pair of concrete coefficient arrays.
The mathematical interpretation is used only in the correctness proof.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar
open Carrier
open scoped Classical

section Native
local instance (K : Type) [Field K] : Height K := trivialHeight K

variable {K X Y : Type} [Field K] [Carrier K X] [Carrier K Y] {a : ℕ} {f : X → Y}

def native (c : Total K f a) : Code K (Box K X K) (Box K Y K) :=
  (c.lower (direct K a)).code

theorem native_good (c : Total K f a) {x : X} {u : Box K X K}
    (e : rel (Eq : K → K → Prop) x u) {P : Box K Y K → Prop}
    (hp : ∀ v, rel (Eq : K → K → Prop) (f x) v → P v) :
    ((native c).run u).Good P a a := by
  have g := (c.lower (direct K a)).spec le_rfl x trivial u e
  exact ⟨hp _ g.ok, g.time.trans (Nat.mul_one a).le, g.height⟩

end Native

variable {K : Type} [Field K] {H : ℕ}

omit [Field K] in
theorem frac_self (u : Fraction K H) : rel (Eq : K → K → Prop) u u :=
  ⟨fun _ => rfl,fun _ => rfl⟩

omit [Field K] in
theorem frac_eq {u v : Fraction K H}
    (e : rel (Eq : K → K → Prop) u v) : u = v :=
  Prod.ext (funext e.1) (funext e.2)

private theorem rep_of_eq {x : Aux K} {u : Fraction K H} (hu : Rep x u)
    (v : Fraction K H) (e : rel (Eq : K → K → Prop) u v) : Rep x v :=
  frac_eq e ▸ hu

private def lowerUnary (K : Type) [Field K] (H : ℕ) :
    UnOp → Code K (Fraction K H) (Fraction K H)
  | .neg => native (certNeg K H)
  | .inv => native (certInv K H)

private def lowerBinary (K : Type) [Field K] (H : ℕ) :
    BinOp → Code K (Fraction K H × Fraction K H) (Fraction K H)
  | .add => native (certAdd K H)
  | .sub => native (certSub K H)
  | .mul => native (certMul K H)
  | .div => native (certDiv K H)

/-- No additional operation on K(X) remains in the resulting code. -/
def backend (K : Type) [Field K] (H : ℕ) :
    letI : Height K := trivialHeight K
    Backend (Aux K) K (Fraction K H) := by
  letI : Height K := trivialHeight K
  refine {
    cap := H
    scale := simCost H
    positive := simCost_pos H
    peak := simCost H
    repr := Rep
    zero := native (certZero K H)
    one := native (certOne K H)
    unary := lowerUnary K H
    binary := lowerBinary K H
    test := native (certIsZero K H)
    gauge := measure K (Fraction K H) (.blank : Gauge K)
    zero_safe := ((certZero K H).lower (direct K (simCost H))).safe
    one_safe := ((certOne K H).lower (direct K (simCost H))).safe
    unary_safe := by
      intro op
      cases op with
      | neg => exact ((certNeg K H).lower (direct K (simCost H))).safe
      | inv => exact ((certInv K H).lower (direct K (simCost H))).safe
    binary_safe := by
      intro op
      cases op with
      | add => exact ((certAdd K H).lower (direct K (simCost H))).safe
      | sub => exact ((certSub K H).lower (direct K (simCost H))).safe
      | mul => exact ((certMul K H).lower (direct K (simCost H))).safe
      | div => exact ((certDiv K H).lower (direct K (simCost H))).safe
    test_safe := ((certIsZero K H).lower (direct K (simCost H))).safe
    zero_work := ((certZero K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
    one_work := ((certOne K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
    unary_work := by
      intro op
      cases op with
      | neg => exact ((certNeg K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
      | inv => exact ((certInv K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
    binary_work := by
      intro op
      cases op with
      | add => exact ((certAdd K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
      | sub => exact ((certSub K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
      | mul => exact ((certMul K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
      | div => exact ((certDiv K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
    test_work := ((certIsZero K H).lower (direct K (simCost H))).work_le.trans_eq (Nat.mul_one _)
    zero_ok := native_good (certZero K H) (x := ()) rfl (rep_of_eq (rep_zero K H))
    one_ok := native_good (certOne K H) (x := ()) rfl (rep_of_eq (rep_one K H))
    unary_ok := ?_
    binary_ok := ?_
    test_ok := ?_
  }
  · intro op x p hp _
    cases op with
    | neg => exact native_good (certNeg K H) (frac_self p) (rep_of_eq (rep_neg hp))
    | inv => exact native_good (certInv K H) (frac_self p) (rep_of_eq (rep_inv hp))
  · intro op x y p q hp hq _ _ h
    have e : rel (Eq : K → K → Prop) (p,q) (p,q) := ⟨frac_self p,frac_self q⟩
    cases op with
    | add => exact native_good (certAdd K H) e (rep_of_eq (rep_add hp hq h))
    | sub => exact native_good (certSub K H) e (rep_of_eq (rep_sub hp hq h))
    | mul => exact native_good (certMul K H) e (rep_of_eq (rep_mul hp hq h))
    | div => exact native_good (certDiv K H) e (rep_of_eq (rep_div hp hq h))
  · intro x p hp _
    refine native_good (certIsZero K H) (frac_self p) (fun v e => ?_)
    change opIsZero p = v at e
    rw [← e,Bool.eq_iff_iff,decide_eq_true_eq]
    exact (rep_isZero hp).symm

end BoundedRank.Scalar
