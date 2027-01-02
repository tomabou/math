import NR15.Root.MdPublish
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

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

variable {gate : Set I → Prop}

open NR15.Tier.Track NR15.Height
variable {Ξ : Set I}


theorem echo_swap (c : Echo Δ L π p 0 A₀) (h : ∀ i ∈ L, i ∈ Δ ↔ i ∈ Ξ)
    (g : ∀ i ∈ L, π i = π' i) :
    Echo Ξ L π' p 0 A₀ := by
  rintro ⟨i,d,e⟩
  obtain ⟨X,b,y,n,m,f,z⟩ := c ⟨i,d,(h i d).mpr e⟩
  refine ⟨X,b,y,n,fun j => ?_,?_,z⟩
  · rw [m j]
    exact and_congr_right (h j)
  rw [Rule.reweight X π' π (fun j k => (g j ((m j).mp k).1).symm)]
  exact f

theorem Replacement.heldEcho
    (a : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (old : A₀ 1 = 1) (z : ∀ i ∈ Ω, False)
    (h : Echo Ξ α.zone π p 0 A₀) : Echo Ξ α.zone (twist Z₀ π) q 0 A₁ := by
  have nn : Z₀ = [] := by
    by_contra b
    obtain ⟨i,v⟩ := List.exists_mem_of_ne_nil _ b
    exact z _ (a.hidden _ v)
  subst Z₀
  rw [twist_nil]
  have e : ∀ x, A₀ x = rewind B X (A₁ x) := fun _ => a.link.equation _
  have r := e 1
  rw [old,a.link.fresh.one] at r
  have m := Rewind.moves a.step a.away
  have g : rewind E X 1 = 1 := by
    have d := m .nil
    rw [← r,zero_add] at d
    exact identical d .nil
  intro b
  obtain ⟨Y,d,y,n,t,f,v⟩ := h b
  have o := erase_side f
  rw [e] at o
  have p₀ := Rewind.inverse (d:=weight π Y) m (by rw [add_zero];exact o)
  refine ⟨Y,0,_,n,t,p₀,?_⟩
  intro j
  rw [wipe_eq,sub_eq_zero] at j
  apply v
  rw [← (rewind E X).apply_symm_apply y,j,map_smul,g,map_smul,wipe_one,smul_zero]

end NR53.Wedge.Spin.Deferred.Nested
