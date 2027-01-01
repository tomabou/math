module

public import Delta.Minor
public import Delta.Order

/-!
Pairs of rows. The row index is a disjoint union of two copies of E.
All changes in this file are made to rows only.
-/
@[expose] public section

namespace Delta
open Matrix Sum Function
noncomputable section

inductive Mode where
  | keep
  | drop
  | free
  deriving DecidableEq, Inhabited

open Mode

abbrev Pair (E : Type*) := E ⊕ E

variable {E m n R : Type*}

def key : Pair E → E := Sum.elim id id

def done [DecidableEq E] (U : Finset E) : E → Mode :=
  fun e => if e ∈ U then keep else drop

def star : E → Mode := fun _ => free

def pick [Add R] (U V : Matrix (Pair E) n R) (σ : E → Mode) : Matrix (Pair E) n R :=
  of fun i j => match σ (key i) with
      | keep => U i j
      | drop => V i j
      | free => U i j + V i j

theorem pick_star [Add R] (U V : Matrix (Pair E) n R) : pick U V star = U + V := rfl

theorem pick_mul [Semiring R] [Fintype m] (U V : Matrix (Pair E) m R)
    (σ : E → Mode) (K : Matrix m n R) :
    pick U V σ * K = pick (U*K) (V*K) σ := by
  ext i j
  cases h : σ (key i) <;>
    simp only [Matrix.mul_apply, pick, of_apply, h, add_mul, Finset.sum_add_distrib]

variable [CommRing R]

/-- Weight an exchanged pair by a scalar and the signed quarter-turn J. -/
def cross (V : Matrix (Pair E) n R) (d : E → R) : Matrix (Pair E) n R :=
  of fun i j => Sum.elim (fun e => d e * V (inr e) j)
    (fun e => -(d e * V (inl e) j)) i

def combine (U V : Matrix (Pair E) n R) (s t : E → R) : Matrix (Pair E) n R :=
  of fun i j => s (key i) * U i j + cross V t i j

theorem combine_inl (U V : Matrix (Pair E) n R) (s t : E → R) (e : E) (j : n) :
    combine U V s t (inl e) j = s e * U (inl e) j + t e * V (inr e) j := rfl

theorem combine_inr (U V : Matrix (Pair E) n R) (s t : E → R) (e : E) (j : n) :
    combine U V s t (inr e) j = s e * U (inr e) j + -(t e * V (inl e) j) := rfl

theorem combine_mul [Fintype n] (U V : Matrix (Pair E) n R) (s t : E → R)
    (K : Matrix n m R) :
    combine U V s t * K = combine (U*K) (V*K) s t := by
  ext (i|i) j <;>
    simp only [Matrix.mul_apply, combine_inl, combine_inr, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc, Finset.mul_sum]

def leftWeight (σ : E → Mode) (e : E) : R := if σ e = drop then 0 else 1
def rightWeight (σ : E → Mode) (d : E → R) (e : E) : R := if σ e = keep then 0 else d e

theorem pick_eq_combine (U V : Matrix (Pair E) n R) (σ : E → Mode) (d : E → R) :
    pick U (cross V d) σ = combine U V (leftWeight σ) (rightWeight σ d) := by
  ext (i|i) j <;> cases h : σ i <;>
    simp [combine_inl, combine_inr, leftWeight, rightWeight, h, pick, cross, key]

variable [Fintype E]

/-- Isotropy for the hyperbolic form. No condition on the diagonal in characteristic two. -/
def Iso (U V : Matrix (Pair E) n R) : Prop := Uᵀ * V + Vᵀ * U = 0

theorem Iso.mul [Fintype n] {U V : Matrix (Pair E) n R} (h : Iso U V)
    (K : Matrix n m R) : Iso (U*K) (V*K) := by
  unfold Iso at *
  rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, ← Matrix.add_mul, h, Matrix.zero_mul, Matrix.mul_zero]

def pairing (U V : Matrix (Pair E) n R) (e : E) (i j : n) :=
  U (inl e) i * V (inl e) j + U (inr e) i * V (inr e) j +
  (V (inl e) i * U (inl e) j + V (inr e) i * U (inr e) j)

theorem Iso.sum {U V : Matrix (Pair E) n R} (h : Iso U V) (i j : n) :
    ∑ e, pairing U V e i j = 0 := by
  have hh := congrArg (fun M : Matrix n n R => M i j) h
  simpa only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type,
    Matrix.zero_apply, pairing, Finset.sum_add_distrib] using hh

private theorem vanishes [IsDomain R] (s t a b c d w x y z : R)
    (hn : s ≠ 0 ∨ t ≠ 0)
    (ha : s*a + t*y = 0) (hc : s*c + -(t*w) = 0)
    (hb : s*b + t*z = 0) (hd : s*d + -(t*x) = 0) :
    a*x + c*z + (w*b + y*d) = 0 := by
  rcases hn with hn | hn
  · apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination x*ha + z*hc + w*hb + y*hd
  · apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination d*ha - b*hc + c*hb - a*hd

variable [DecidableEq E] [IsDomain R]

theorem Iso.focus {U V : Matrix (Pair E) (Pair E) R} (h : Iso U V) (s t : E → R)
    (hp : (combine U V s t).det ≠ 0) (e : E) (i j : Pair E)
    (hi : key i = e) (hj : key j = e) :
    let K := (combine U V s t).adjugate
    pairing (U*K) (V*K) e i j = 0 := by
  let P := combine U V s t
  let K := P.adjugate
  change pairing (U*K) (V*K) e i j = 0
  have off (f : E) (_ : f ∈ Finset.univ) (hf : f ≠ e) :
      pairing (U*K) (V*K) f i j = 0 := by
    have hn : s f ≠ 0 ∨ t f ≠ 0 := by
      by_contra! he
      exact hp (det_eq_zero_of_row_eq_zero (inl f) (by simp [combine_inl, he]))
    have heq : combine (U*K) (V*K) s t = P.det • 1 := by
      rw [← combine_mul]; exact mul_adjugate P
    have hz (k l : Pair E) (hk : key k = f) (hl : key l = e) :
        combine (U*K) (V*K) s t k l = 0 := by
      rw [heq, Matrix.smul_apply, Matrix.one_apply_ne (fun a => hf (hk.symm.trans
        ((congrArg key a).trans hl))), smul_zero]
    exact vanishes _ _ _ _ _ _ _ _ _ _ hn
      (hz (inl f) i rfl hi) (hz (inr f) i rfl hi) (hz (inl f) j rfl hj) (hz (inr f) j rfl hj)
  have hs := (h.mul K).sum i j
  rwa [Finset.sum_eq_single e off (by simp)] at hs

end
end Delta
