import NR53.PrintSample

/-! Two disjoint sets of columns record the direct sum between children. The signs for the two possible cross orders agree. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {Dₐ Dᵦ : Matrix I I F} {d₀ d₁ : I → I → F}

omit [Fintype I] in
theorem Samples.join (u : Samples L B d₀ Dₐ) (v : Samples J E d₀ Dₐ)
    (r : Confined B L) (s : Confined E J) (d : Disjoint L J)
    (x : ∀ i ∈ L, ∀ j ∈ J, Dₐ i j = 0) (y : ∀ i ∈ J, ∀ j ∈ L, Dₐ i j = 0) :
    Samples (L ∪ J) (B.trans E) d₀ Dₐ := by
  have f : L ⊆ Jᶜ := fun _ e => Set.disjoint_left.mp d e
  have g : J ⊆ Lᶜ := fun _ e => Set.disjoint_left.mp d.symm e
  constructor
  · rintro i (m|m)
    · rw [LinearEquiv.trans_apply,s.fixed ((r.simple m).more f),u.axis_at i m]
    · rw [LinearEquiv.trans_apply,r.keep (g m),v.axis_at i m]
  rintro i (a|a) j (b|b)
  · have k : OnAxes L (basisElt F i * basisElt F j) := by
      simpa using ((OnAxes.unit (S:=L) (F:=F)).left b).left a
    rw [LinearEquiv.trans_apply,s.fixed ((r.inside (Set.Subset.refl _) k).more f),u.pair_at i a j b]
  · rw [r.across s d a b (u.axis_at i a),u.axis_at i a,v.axis_at j b,
      x i a j b,zero_smul,add_zero]
  · have h : B.trans E = E.trans B := LinearEquiv.ext (r.commute d s.inside s.remote)
    rw [h,s.across r d.symm a b (v.axis_at i a),u.axis_at j b,v.axis_at i a,
      y i a j b,zero_smul,add_zero]
  · have k : OnAxes Lᶜ (basisElt F i * basisElt F j) := by
      simpa using ((OnAxes.unit (S:=Lᶜ) (F:=F)).left (g b)).left (g a)
    rw [LinearEquiv.trans_apply,r.fixed k,v.pair_at i a j b]

omit [Fintype I] in
theorem Samples.flat (d : ∀ i ∈ L, d₀ i = axis F i)
    (b : ∀ i ∈ L, ∀ j ∈ L, Dₐ i j = 0) :
    Samples L (LinearEquiv.refl F D) d₀ Dₐ :=
  ⟨fun i m => by rw [d i m];rfl,
    fun i m j n => by rw [b i m j n,zero_smul,add_zero,d i m,d j n];rfl⟩
end Spin

end NR53.Wedge
