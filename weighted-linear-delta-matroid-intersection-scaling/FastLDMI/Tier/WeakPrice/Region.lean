import FastLDMI.Tier.WeakPrice.Point

/-! # Old positions supporting a restricted label -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}


def Scope (σ k : V → V) (h : V) (c : V → Prop) :=
  ∀ i, c i → σ i ≠ i → k i = k h

def Except (σ k : V → V) (h : V) (c : V → Prop) :=
  ∀ i, c i → σ i ≠ i → k i ≠ k h

def Columns (k : V → V) (h : V) (F : Matrix V V K) :=
  ∀ ⦃i j⦄, F i j ≠ 0 → k j = k h

theorem rows_tr (v : Rows σ F) (s : Stationary σ A) : Rows σ (F*Aᵀ) := by
  have u : Stationary σ Aᵀ := by
    constructor
    · intro i h j; rw [transpose_apply,s.col _ h,one_apply,one_apply]; simp [eq_comm]
    intro i h j; rw [transpose_apply,s.row _ h,one_apply,one_apply]; simp [eq_comm]
  exact u.preserve v

theorem columns_tr (v : Columns k h F) (a : Aligned k A) : Columns k h (F*Aᵀ) := by
  intro i j n
  rw [Matrix.mul_apply] at n
  obtain ⟨l,_,o⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp o
  exact (a (show A j l ≠ 0 from q)).trans (v p)

theorem enter_blank (a : Blank σ X) (g k : V → V) :
    Blank σ (Sectional.enter g k X) := by
  intro i f j
  simp [Sectional.enter,Sectional.diagonal,a _ f]

theorem blank_basis (v : Blank σ X) (s : Stationary σ A)
    (u : IsUnit A.det) : Blank σ (Table.inBasis A X) := by
  intro i f j
  have e : ∀ k, ((A⁻¹)ᵀ * X) i k = 0 := by
    intro k
    rw [Matrix.mul_apply]
    simp [((s.inverse u).col i f),one_apply,v i f]
  rw [Table.inBasis,Matrix.mul_apply]
  simp [e]

theorem keep_diag (v : Blank σ X) (a : Alt X) (u : Scope σ k h c) :
    Trial.EqualOn c (Sectional.diagonal k X) X := by
  intro i j y z
  by_cases p : σ i = i
  · simp [Sectional.diagonal,v _ p]
  by_cases q : σ j = j
  · simp [Sectional.diagonal,v.zero a q]
  exact diagonal_in ((u _ y p).trans (u _ z q).symm) _

theorem keep_enter (v : Blank σ X) (a : Alt X) (z : Merges k g)
    (u : Scope σ g h c) (o : Except σ k h c) (r : Columns k h E) :
    Trial.EqualOn c (E * Sectional.enter k g X) (E * X) := by
  intro i j _ y
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  by_cases b : E i t = 0
  · rw [b,zero_mul,zero_mul]
  by_cases q : σ j = j
  · simp [Sectional.enter,Sectional.diagonal,v.zero a q]
  have h : g t = g j := (z (r b)).trans (u _ y q).symm
  have d : k t ≠ k j := fun e => o _ y q (e.symm.trans (r b))
  rw [Sectional.enter,Matrix.sub_apply,diagonal_in h,diagonal_out d,sub_zero]

theorem basis_enter (u : IsUnit u₀.A.det) (E X : Matrix V V K) (u₁ : Point V K) :
    E * u₀.Aᵀ * slab X u₀ u₁ * u₀.A = E * Sectional.enter u₀.m u₁.m X := by
  rw [Matrix.mul_assoc E,Matrix.mul_assoc E,slab_back u]

end
end FastLDMI.Tier.WeakPrice
