import NR53.WideLabUpperSite
import NR53.WideLabUpperKeep

/-! Place each virtual root immediately before its first real positive ancestor. These moves leave the upper record indices intact. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

namespace Align
variable {u₀ u₁ u₂ u₃ : Upper I} {check : Check F I} {k₀ : ℤ}
local notation "Tab" => ℤ × Structure I
variable {T₀ T₁ : List (ℤ × Structure I)} {κ : (ℤ × Structure I) → ℕ}

inductive Motion : Upper I → Upper I → Prop
  | stay (c : Upper I) : Motion c c
  | next {a b c : Upper I} (u : Motion a b) (v : Motion b c) : Motion a c
  | join {a b c d : Upper I} (u : Motion a b) (v : Motion c d) :
      Motion (.merge a c) (.merge b d)
  | lift {a b : Upper I} {l : ℤ} (u : Motion a b) : Motion (.rise l a) (.rise l b)
  | unit (a : Upper I) : Motion a (.merge (.real .void) a)
  | rotate (a b c : Upper I) : Motion (.merge a (.merge b c)) (.merge (.merge a b) c)
  | trade (a : Upper I) (l : ℤ) (α : Structure I) (c : Upper I) :
      Motion (.merge (.merge a (.cut l α)) c) (.merge (.merge a c) (.cut l α))

theorem Motion.props (u : Motion c d₀) :
    c.zone = d₀.zone ∧ c.hidden = d₀.hidden ∧ c.nodes = d₀.nodes ∧
    (∀ i j, c.full.together i j ↔ d₀.full.together i j) ∧
    (∀ l α, c.Site l α ↔ d₀.Site l α) ∧
    (∀ s, c.uniform s ↔ d₀.uniform s) := by
  induction u with
  | stay => exact ⟨rfl,rfl,rfl,fun _ _ => .rfl,fun _ _ => .rfl,fun _ => .rfl⟩
  | next _ _ a b =>
    exact ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,
      fun i j => (a.2.2.2.1 i j).trans (b.2.2.2.1 i j),
      fun l α => (a.2.2.2.2.1 l α).trans (b.2.2.2.2.1 l α),
      fun s => (a.2.2.2.2.2 s).trans (b.2.2.2.2.2 s)⟩
  | join _ _ a b =>
    exact ⟨congrArg₂ (· ∪ ·) a.1 b.1,congrArg₂ (· ∪ ·) a.2.1 b.2.1,
      congrArg₂ (· + ·) a.2.2.1 b.2.2.1,
      fun i j => or_congr (a.2.2.2.1 i j) (b.2.2.2.1 i j),
      fun l α => or_congr (a.2.2.2.2.1 l α) (b.2.2.2.2.1 l α),
      fun s => and_congr (a.2.2.2.2.2 s) (b.2.2.2.2.2 s)⟩
  | @lift a b l _ h =>
    refine ⟨h.1,h.2.1,congrArg (· + 1) h.2.2.1,?_,h.2.2.2.2⟩
    intro i j
    change (i ∈ a.zone ∧ j ∈ a.zone) ↔ (i ∈ b.zone ∧ j ∈ b.zone)
    rw [h.1]
  | unit =>
    simp [zone,hidden,full,nodes,Site,uniform,Structure.zone,Structure.nodes,Structure.together,
      Structure.uniform]
  | rotate =>
    simp [zone,hidden,full,nodes,Site,uniform,Structure.zone,Structure.together,
      add_assoc,Set.union_assoc,or_assoc,and_assoc]
  | trade =>
    simp [zone,hidden,full,nodes,Site,uniform,Structure.zone,Structure.together,
      Set.union_right_comm,or_right_comm]

end Align
end Upper
end NR53.Wedge.Spin.Deferred
