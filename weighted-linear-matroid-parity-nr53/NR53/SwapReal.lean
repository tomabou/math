import NR53.SwapFull
import NR53.Related

/-! For a physical branch the exact star at all positive lengths is equivalent to the linear image computed at formation. -/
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
variable {P₀ Q₀ : FamilyOut F I} {Z : Set (Ext F (I → F))}

def installed (P₀ : FamilyOut F I) (p : I → ℤ) (A : Form F V) (j : I) (v : I → F) :=
  transfer P₀ ((push (rebase j v)).toLinearMap.comp A.C) (peak p A j v)

theorem earlier_span (o : ∀ i, s i % 2 = 1) (u : Legal p s A) (g : Allowed p s j v)
    (e : 0 < l) (c : Realizes p s P₀ Z) (r : Related P₀ Q₀ (single j v A))
    (h : Realizes (stretch p j l) s Q₀ (stars F j L)) :
    (Submodule.span F Z).map (peak p A j v) = Submodule.span F (stars F j L) := by
  have eq : peak p A j v '' tightSet P₀ = tightSet Q₀ := by
    ext y
    constructor
    · rintro ⟨t,⟨w,b,x,f⟩,rfl⟩
      obtain ⟨b',z,hy⟩ := (r w (single j v A x)).mpr ⟨_,⟨_,_,f⟩,rfl⟩
      obtain ⟨d,a⟩ := c.bound f
      have h₁ := lifted u g d o a e
      have m := identical h₁.forget_side (h.bound hy).1.forget_side
      exact ⟨_,_,_,m.symm ▸ hy⟩
    · rintro ⟨w,b,x,f⟩
      obtain ⟨z,⟨d,t,g'⟩,rfl⟩ := (r w x).mp ⟨_,_,f⟩
      obtain ⟨m,y⟩ := c.bound g'
      exact ⟨t,⟨_,_,_,g'⟩,identical (lifted u g m o y e).forget_side (h.bound f).1.forget_side⟩
  rw [← c.span,Submodule.map_span,eq,h.span]

theorem installed_valid (o : ∀ i, s i % 2 = 1) (u : Legal p s A) (g : Allowed p s j v)
    (c : Realizes p s P₀ Z)
    (f : (Submodule.span F Z).map (peak p A j v) = Submodule.span F (stars F j L)) (e : 0 < l) :
    Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j L) := by
  refine ⟨⟨1,1,c.empty,?_,?_⟩,?_,?_⟩
  · change push (rebase j v) (A.C 1) = 1
    rw [A.one,map_one]
  · change focus j (push _ ((exactForm p A).C 1)) = 1
    rw [Form.one,map_one,focus_empty]
  · rintro w b _ _ ⟨x,y,r,rfl,rfl⟩
    obtain ⟨z,t⟩ := c.bound r
    exact ⟨lifted u g z o t e,t⟩
  · rw [installed,transfer_set,← Submodule.map_span,c.span,f]

theorem installed_raw : Related P₀ (installed P₀ p A j v) (single j v A) := by
  intro w x
  constructor
  · rintro ⟨_,_,z,t,r,e,_⟩
    exact ⟨z,⟨_,t,r⟩,e⟩
  · rintro ⟨z,⟨_,t,r⟩,rfl⟩
    exact ⟨_,_,_,t,r,rfl,rfl⟩

end Spin

end NR53.Wedge
