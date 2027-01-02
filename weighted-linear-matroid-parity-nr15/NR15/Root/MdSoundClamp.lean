import NR15.Root.MdSoundRoute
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


open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}


theorem quiet_real {u₀ u₁ : Check F I} {α₀ : Spin.Structure I}
    (h : Spin.Taped u₀ r o α₀ π p s P A₀) (l : α₀.nodes = 0) :
    Spin.Taped u₁ r o α₀ π p s P A₀ := by
  induction h with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d i j =>
    rw [Spin.Structure.nodes] at l
    exact .merge (i (by omega)) (j (by omega)) d
  | raise => rw [Spin.Structure.nodes] at l; omega
  | adjust _ a b c => exact .adjust (c l) a b

theorem quiet_upper {u₀ u₁ : Check F I}
    (h : Upper.Taped u₀ r o α ρ π p s P A₀) (l : α.nodes = 0) :
    Upper.Taped u₁ r o α ρ π p s P A₀ := by
  induction h with
  | real a => exact .real (quiet_real a l)
  | cut a b c d e => exact .cut a b c d e
  | merge _ _ d i j =>
    rw [Upper.nodes] at l
    exact .merge (i (by omega)) (j (by omega)) d
  | raise => rw [Upper.nodes] at l; omega
  | adjust _ a b c => exact .adjust (c l) a b

theorem Reserved.clamp {g₀ : Set I → Prop}
    (h : Reserved g₀ τ grades Δ o signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (c : α.nodes = 0 ∨
      ∀ L ⊆ α.zone, gate L → g₀ L ∧ (∀ i ∈ L, i ∈ Δ ↔ i ∈ Ξ)) :
    Projected gate Ξ τ grades Δ o signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁ := by
  refine ⟨h.base,?_⟩
  intro J y a b
  obtain ⟨on,x,z,v,w⟩ := h.sound a b
  refine ⟨on,x,z,v,w.tracked,?_⟩
  intro nz sel C₀ pre start
  obtain ⟨ρ',Z₀,q,t,P,A₂,B,E,X,c₀,h₀,u⟩ := w.make nz sel pre start
  refine ⟨ρ',Z₀,q,t,P,A₂,B,E,X,c₀,h₀,?_,u.balance,u.shows,u.marks⟩
  rcases c with zero|same
  · exact quiet_upper u.tape zero
  apply u.tape.limitCheck
  intro o L π p s l j v G g v₀
  refine ⟨v₀.1,?_⟩
  intro x
  obtain ⟨pass,flip⟩ := same L g x
  exact echo_swap (v₀.2 pass) flip (fun _ _ => rfl)

end NR53.Wedge.Spin.Deferred.Nested
