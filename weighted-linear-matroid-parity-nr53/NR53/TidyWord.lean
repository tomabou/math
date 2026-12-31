import NR53.SwapWords

/-! Nonzero exterior words determine the underlying physical set, independently of their sign and order. -/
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

omit [Fintype I] in
theorem term_live (F : Type) [Field F] (n : X.Nodup) : term F X ≠ 0 := by
  intro h
  rw [← from_empty n,← map_zero (toggle F X)] at h
  exact one_ne_zero ((toggle F X).injective h)

omit [Fintype I] in
theorem term_test (n : X.Nodup) (i : I) :
    basisElt F i * term F X = 0 ↔ i ∈ X := by
  constructor
  · intro e
    by_contra h
    exact term_live F (List.nodup_cons.mpr ⟨h,n⟩) e
  · intro h
    obtain ⟨c,hc⟩ := term_perm (F:=F) (List.perm_cons_erase h)
    rw [hc,mul_smul_comm]
    change c • (basisElt F i * (basisElt F i * term F _)) = _
    rw [← mul_assoc,basisElt,gen_self,zero_mul,smul_zero]

omit [Fintype I] in
theorem term_order (m : X.Nodup) (n : Y.Nodup)
    (e : term F X.reverse = term F Y.reverse) : X.Perm Y := by
  apply List.perm_ext_iff_of_nodup m n |>.mpr
  intro i
  have u := term_test (F:=F) (List.nodup_reverse.mpr m) i
  have v := term_test (F:=F) (List.nodup_reverse.mpr n) i
  rw [e,List.mem_reverse] at u
  rw [List.mem_reverse] at v
  exact u.symm.trans v

omit [DecidableEq I] [Fintype I] in
theorem reorder_cost (g : X.Perm Y) (p : I → ℤ) : weight p X = weight p Y := (g.map p).sum_eq

omit [Fintype I] in
theorem reorder_price (g : X.Perm Y) (p : I → ℤ) : twist X p = twist Y p := by
  ext i
  simp [twist,g.mem_iff]
end Spin

end NR53.Wedge
