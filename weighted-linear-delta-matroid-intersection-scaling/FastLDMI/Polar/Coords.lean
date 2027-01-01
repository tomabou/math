import FastLDMI.Polar.Weight

/-!
# Complementary coordinates of a hyperbolic space

The chosen coordinate is z at positions in the set, and p elsewhere.
A weight is assigned to every coordinate, including the opposite one.
All pairings are used as quadratic forms, including in characteristic two.
-/

open Matrix Finset Sum
open scoped Matrix symmDiff
namespace FastLDMI.Polar
abbrev H (V : Type) := V ⊕ V
abbrev Rep (V K : Type) := Matrix (H V) V K
abbrev Change (V K : Type) := Matrix (H V) (H V) K

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {J D : Finset V} {i : V} {x y : H V → K}

def spot (J : Finset V) (i : V) : H V := if i ∈ J then inl i else inr i
def other (J : Finset V) (i : V) : H V := (spot J i).swap
def top (J : Finset V) (x : H V → K) : V → K := x ∘ spot J
def bot (J : Finset V) (x : H V → K) : V → K := x ∘ other J
def upper (J : Finset V) (P : Rep V K) := P.submatrix (spot J) id
def lower (J : Finset V) (P : Rep V K) := P.submatrix (other J) id

def put (J : Finset V) (x y : V → K) : H V → K
  | inl i => if i ∈ J then x i else y i
  | inr i => if i ∈ J then y i else x i

def stack (J : Finset V) (A B : Matrix V V K) : Rep V K :=
  Matrix.of fun u i => put J (fun j => A j i) (fun j => B j i) u

def price (q : V → ℤ) : H V → ℤ := Sum.elim q (-q)
def scale (q : V → ℤ) (J : Finset V) : V → ℤ := price q ∘ spot J
def score (q : V → ℤ) (J : Finset V) : ℤ := ∑ i, scale q J i
def cost (q : V → ℤ) (J : Finset V) : ℤ := ∑ i ∈ J, q i

def energy (x : H V → K) : K := (x ∘ inl) ⬝ᵥ (x ∘ inr)

omit [Fintype V] in
@[simp] theorem top_put (J : Finset V) (x y : V → K) : top J (put J x y) = x := by
  ext i; by_cases e : i ∈ J <;> simp [top,put,spot,e]

omit [Fintype V] in
@[simp] theorem bot_put (J : Finset V) (x y : V → K) : bot J (put J x y) = y := by
  ext i; by_cases e : i ∈ J <;> simp [bot,put,other,spot,e]

omit [Fintype V] in
@[simp] theorem put_parts (J : Finset V) (x : H V → K) : put J (top J x) (bot J x) = x := by
  ext u
  cases u with
  | inl i | inr i => by_cases e : i ∈ J <;> simp [put,top,bot,other,spot,e]

omit [Fintype V] in
theorem parts (J : Finset V) (e : top J x = top J y) (f : bot J x = bot J y) : x = y := by
  rw [← put_parts J x,e,f,put_parts]

omit [Fintype V] in
@[simp] theorem top_zero (J : Finset V) : top J (0 : H V → K) = 0 := rfl

omit [Fintype V] in
@[simp] theorem bot_zero (J : Finset V) : bot J (0 : H V → K) = 0 := rfl

omit [Fintype V] in
theorem top_switch (J D : Finset V) (x : H V → K) (i : V) :
    top (J ∆ D) x i = if i ∈ D then bot J x i else top J x i := by
  by_cases p : i ∈ J <;> by_cases q : i ∈ D <;>
    simp [top,spot,bot,other,p,q,mem_symmDiff]

omit [Fintype V] in
theorem bot_switch (J D : Finset V) (x : H V → K) (i : V) :
    bot (J ∆ D) x i = if i ∈ D then top J x i else bot J x i := by
  by_cases p : i ∈ J <;> by_cases q : i ∈ D <;>
    simp [top,spot,bot,other,p,q,mem_symmDiff]

theorem top_mv (J : Finset V) (P : Rep V K) (v : V → K) :
    top J (P *ᵥ v) = upper J P *ᵥ v := rfl

theorem bot_mv (J : Finset V) (P : Rep V K) (v : V → K) :
    bot J (P *ᵥ v) = lower J P *ᵥ v := rfl

theorem upper_mul (J : Finset V) (P : Rep V K) (A : Matrix V V K) :
    upper J (P*A) = upper J P * A := rfl

theorem lower_mul (J : Finset V) (P : Rep V K) (A : Matrix V V K) :
    lower J (P*A) = lower J P * A := rfl

omit [Fintype V] in
@[simp] theorem upper_stack (J : Finset V) (A B : Matrix V V K) :
    upper J (stack J A B) = A := Matrix.ext fun i j =>
  congrFun (top_put J (fun k => A k j) (fun k => B k j)) i

omit [Fintype V] in
@[simp] theorem lower_stack (J : Finset V) (A B : Matrix V V K) :
    lower J (stack J A B) = B := Matrix.ext fun i j =>
  congrFun (bot_put J (fun k => A k j) (fun k => B k j)) i

omit [Fintype V] in
theorem pair_ext (J : Finset V) {P R : Rep V K} (e : upper J P = upper J R)
    (f : lower J P = lower J R) : P = R := by
  refine Matrix.ext fun i j => ?_
  apply congrFun (a := i)
  exact parts J (x := fun u => P u j) (y := fun u => R u j)
    (funext fun k => congrArg (fun a : Matrix V V K => a k j) e)
    (funext fun k => congrArg (fun a : Matrix V V K => a k j) f)

theorem energy_eq (J : Finset V) (x : H V → K) : energy x = top J x ⬝ᵥ bot J x := by
  apply sum_congr rfl
  intro i _
  by_cases e : i ∈ J <;> simp [top,bot,spot,other,e,mul_comm]

omit [Fintype V] in
theorem price_other (q : V → ℤ) (J : Finset V) :
    price q ∘ other J = -scale q J := by
  ext i; by_cases e : i ∈ J <;> simp [scale,spot,other,price,e]

theorem score_eq (q : V → ℤ) (J : Finset V) :
    score q J = 2 * cost q J - ∑ i, q i := by
  have h (i : V) : scale q J i = 2 * (if i ∈ J then q i else 0) - q i := by
    by_cases e : i ∈ J <;> simp [scale,spot,price,e] <;> omega
  simp only [score,h,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,cost]

end FastLDMI.Polar
