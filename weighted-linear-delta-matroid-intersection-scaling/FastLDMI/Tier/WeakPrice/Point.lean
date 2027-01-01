import FastLDMI.Tier.WeakPrice.Inject

/-! # Intermediate endpoints of the old Prefix and cut chronology -/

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


structure Point (V K : Type) where
  m : V → V
  q : V → ℤ
  A : Matrix V V K

def Prefix (x : Store V K) (σ : V → V) (X : Matrix V V K) (d : Point V K) :=
  Track σ x.m x.q d.m d.q d.A (Sectional.diagonal d.m X)

def slab (X : Matrix V V K) (d e : Point V K) :=
  Table.inBasis d.A (Sectional.enter d.m e.m X)

def After (σ : V → V) (X : Matrix V V K) (d e : Point V K) :=
  Track σ d.m d.q e.m e.q (e.A * d.A⁻¹) (slab X d e)

def origin (x : Store V K) : Point V K := ⟨x.m,x.q,1⟩

variable {u₀ u₁ u₂ : Point V K}

theorem slab_back (u : IsUnit u₀.A.det) (X : Matrix V V K) (u₁ : Point V K) :
    u₀.Aᵀ * slab X u₀ u₁ * u₀.A = Sectional.enter u₀.m u₁.m X := by
  rw [slab,Table.inBasis,←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,
    nonsing_inv_mul _ u,transpose_one,Matrix.one_mul,Matrix.mul_assoc,nonsing_inv_mul _ u,
    Matrix.mul_one]

theorem enter_comp (u₀ u₁ u₂ : Point V K) (X : Matrix V V K) :
    Sectional.enter u₁.m u₂.m X + Sectional.enter u₀.m u₁.m X = Sectional.enter u₀.m u₂.m X := by
  unfold Sectional.enter; abel

theorem slab_comp (u : IsUnit u₁.A.det) (X : Matrix V V K) (u₀ u₂ : Point V K) :
    (u₁.A*u₀.A⁻¹)ᵀ * slab X u₁ u₂ * (u₁.A*u₀.A⁻¹) + slab X u₀ u₁ = slab X u₀ u₂ := by
  rw [transpose_mul,Matrix.mul_assoc ((u₀.A⁻¹)ᵀ),Matrix.mul_assoc ((u₀.A⁻¹)ᵀ),
    ←Matrix.mul_assoc (u₁.Aᵀ * _),slab_back u]
  simp only [slab,Table.inBasis,Matrix.mul_assoc,← Matrix.mul_add,← Matrix.add_mul,enter_comp]

theorem after_trans (v : After σ X u₀ u₁) (w : After σ X u₁ u₂)
    (u : IsUnit u₁.A.det) : After σ X u₀ u₂ := by
  have t := Track.trans v w
  rw [slab_comp u,Matrix.mul_assoc,←Matrix.mul_assoc u₁.A⁻¹,nonsing_inv_mul _ u,Matrix.one_mul] at t
  exact t

theorem after_refl (d : Clean σ u₀.m) (u : IsUnit u₀.A.det) (X : Matrix V V K) :
    After σ X u₀ u₀ := by
  rw [After,mul_nonsing_inv _ u,slab,Sectional.enter,sub_self,Table.inBasis,Matrix.mul_zero,Matrix.zero_mul]
  exact Track.refl d _

theorem after_prefix (v : Prefix x σ X u₀) (w : After σ X u₀ u₁) : Prefix x σ X u₁ := by
  have k : IsUnit u₀.A.det := Track.unit v
  have t := Track.trans v w
  rw [slab_back k,Matrix.mul_assoc,nonsing_inv_mul _ k,Matrix.mul_one,Sectional.enter,sub_add_cancel] at t
  exact t

theorem initial (s : Clean σ x.m) (a : Between x.m X) : Prefix x σ X (origin x) := by
  have e : Sectional.diagonal x.m X = 0 := by
    ext i j; by_cases k : x.m i = x.m j
    · rw [diagonal_in k,a _ _ k]; rfl
    exact diagonal_out k _
  simp only [Prefix,origin,e]
  exact Track.refl s _

end
end FastLDMI.Tier.WeakPrice
