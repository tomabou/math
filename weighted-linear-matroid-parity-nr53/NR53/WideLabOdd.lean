import NR53.WideLabMarkedFlip

/-! D.6. A formula for the old pivot coefficient on each real axis is enough to determine the new pivot column by an odd kernel. The common scalar and order of the hidden slots need not be chosen algorithmically. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}

variable {z z' : I} {W X Y : List I}
  {P₀ P₁ : (I → F) →ₗ[F] (I → F)}

variable {S : Set I} {K : Form F (I → F)}

/-- X is the list of real reversals. W may also include auxiliary axes.
Only the real input columns, in S, are used to normalize the pivot. -/
def Samples (S : Set I) (B : Op) (j : I) (X : List I)
    (K : Form F (I → F)) (W : List I) (f : Dual F (I → F)) :=
  ∀ i ∈ S, firstVec (B ((toggle F X).symm (basisElt F i))) j = signal K W f i

theorem Samples.kernel (r : Samples S B j X K W f)
    (u : W.Nodup) (v : Boundary j Y k)
    (h : Spin B) (e : vac (pivot B X Y 1) ≠ 0)
    (m : Remote (pivot B X Y) S) (loc : k ∈ S) :
    KernelLine (oddMatrix K W f) (oddVector K W f) ∧
      ∀ z, oddMatrix K W f *ᵥ z = 0 → z ≠ 0 →
        ∃ d : F, d ≠ 0 ∧ ∀ i ∈ S, raised K W f z i = d * outCol (pivot B X Y) k i := by
  obtain ⟨c,nc,a⟩ := v.read (F:=F)
  let N := pivot B X Y
  let d := (vac (N 1))⁻¹*c
  have nd : d ≠ 0 := mul_ne_zero (inv_ne_zero e) nc
  have g (i) (t : i ∈ S) : outCol N k i = d * signal K W f i := by
    change (vac (N 1))⁻¹ * firstVec (toggle F Y (B ((toggle F X).symm (basisElt F i)))) k =
      (_*c) * signal K W f i
    rw [a,r _ t,mul_assoc]
  have nz : signal K W f ≠ 0 := by
    intro z
    apply col_ne (pivot_spin h X Y) e k
    ext i
    by_cases t : i ∈ S
    · change outCol N k i = 0
      rw [g _ t,z,Pi.zero_apply,mul_zero]
    exact m.column t loc
  obtain ⟨q,w⟩ := line u nz
  refine ⟨q,?_⟩
  intro z t y
  obtain ⟨s,p,b⟩ := w z t y
  refine ⟨s/d,div_ne_zero p nd,?_⟩
  intro i l
  change raised K W f z i = _ * outCol N k i
  rw [b,Pi.smul_apply,smul_eq_mul,g _ l,← mul_assoc,div_mul_cancel₀ _ nd]

end NR53.Wedge.Spin.Deferred
