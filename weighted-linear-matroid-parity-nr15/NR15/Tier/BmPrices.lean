import NR15.Tier.BmPhysical
import NR53.GrebeEmpty
import NR53.PriceTest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover


variable {U₀ : Finset I}

theorem physical_terms (c : Upper.Build r α ρ π p s P A₀)
    (e : physical α.zone A₀ P U₀ w d x y) :
    (↑U₀ : Set I) ⊆ α.zone ∧ w = ∑ i ∈ U₀, π i := by
  obtain ⟨u,X,m⟩ := e
  obtain ⟨Y,f,t,_,h⟩ := (c.reads _ _ _).mp ⟨_,u⟩
  have a := term_order (F:=F) (c.distinct f) m.nodup (A₀.injective (h.symm.trans m.equation))
  have g (i : I) : i ∈ Y ↔ i ∈ U₀ := by
    rw [a.mem_iff,m.labels]
    simp [footprint]
  exact ⟨fun i u => f.belongs _ ((g i).mpr u),
    t.symm.trans ((sum_weight _ _ (c.distinct f)).trans
      (congrArg (fun Z : Finset I => ∑ i ∈ Z, π i) (by ext;simp [g])))⟩

theorem physical_priced (c : Upper.Build r α ρ π p s P A₀) :
    Wedge.Recover.Priced (physical α.zone A₀ P) α.zone π :=
  fun e => physical_terms c e

theorem physical_unit (c : Upper.Build r α ρ π p s P A₀)
    (g : Realizes p s P (stars F a α.zone)) :
    UnitAtEmpty (physical α.zone A₀ P) := by
  intro w d x y e
  have u : w = 0 := by simpa using (physical_terms c e).2
  subst w
  obtain ⟨q,X,m⟩ := e
  have v : X = [] := List.eq_nil_iff_forall_not_mem.mpr fun i => by
    rw [m.labels]; simp [footprint]
  have z : x = 1 := by rw [m.equation,v]; exact c.confined.one
  subst x
  have k : y ∈ Submodule.span F (stars F a α.zone) := by
    rw [← g.span]
    exact Submodule.subset_span ⟨_,_,_,q⟩
  exact (agree_star (g.bound g.empty).1 (g.bound q).1 (Submodule.subset_span (Or.inl rfl)) k
    (by intro e; have := congrArg (vac (F:=F)) e; simp at this)).1.symm

end NR53.Wedge.Spin.Deferred.Nested
