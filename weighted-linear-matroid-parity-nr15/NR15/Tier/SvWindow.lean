import NR15.Tier.SvBuild
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

theorem Bound.conj (h : Bound s s M d) (r : Bound s t (adj g) e) :
    Bound t t (shift g M) (d + 2*e) := by
  rw [show d + 2*e = e+d+e by omega]
  exact (r.reverse.chain h).chain r

theorem unshift (g : Spin B) (M : Endo) : shift g.reverse (shift g M) = M := by
  apply LinearMap.ext
  intro p
  rw [← adj_back g p,shift_adj,shift_adj,adj_back,adj_back]

theorem Bound.unconj (h : Bound t t (shift g M) d) (r : Bound s t (adj g) e) :
    Bound s s M (d+2*e) := by
  simpa only [unshift] using h.conj r.reverse

theorem pair_bound (h : Legal s t A) : Bound s s (adj (paired A)) 0 :=
  (degree_pair h).bound

theorem Stamp.complete (h : Stamp Y L g s S d N) (l : L = Set.univ)
    (u : Legal s t A) : Bound s s (shift (g.chain (paired A)) (proj Y)) d := by
  have k := h.degree.bound.conj (pair_bound u)
  rw [l,Set.univ_inter] at k
  rw [shift_chain g (paired A),← add_zero d]
  exact k

theorem Stamp.limit (h : Stamp Y L g s S d N) (l : L = Set.univ)
    (u : Legal s t A) (z : 0 ≤ e)
    (a : Bound s s (shift (g.chain (paired A)) (proj Y)) e) : d ≤ e := by
  by_cases m : 0 < d
  · rw [shift_chain g (paired A)] at a
    have k := a.unconj (pair_bound u)
    rw [mul_zero,add_zero,← Set.univ_inter Y,← l] at k
    exact h.degree.compare (h.wet m).nz k
  omega

variable {W G : Matrix I I F}

def OneSide (s t : I → ℤ) (W : Matrix I I F) (d : ℤ) :=
  ∀ i j, W i j ≠ 0 → s j ≤ t i + d

structure Window (s t : I → ℤ) (W : Matrix I I F) (d : ℤ) : Prop where
  unit : IsUnit W
  front : OneSide s t W d
  back : OneSide t s W⁻¹ d

theorem OneSide.widen (h : OneSide s t W d) (r : d ≤ e) : OneSide s t W e := by
  intro i j m
  have := h i j m
  omega

theorem Window.widen (h : Window s t W d) (r : d ≤ e) : Window s t W e :=
  ⟨h.unit,h.front.widen r,h.back.widen r⟩

theorem Window.forward (h : Window s t W d) : W * W⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)

theorem Window.reverse (h : Window s t W d) : W⁻¹ * W = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)

end NR15.Radius
