import NR53.LeafOrder

/-! Orienting real pairs preserves every upper level and its duration. -/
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
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {a₀ a₁ m n : ℕ}
set_option linter.unusedSectionVars false
variable {recall : ℕ → Set I → Form F (I → F) → Prop} {R : I → I → Prop} {γ η : Structure I}

inductive SameLevels : Structure I → Structure I → Prop
  | refl (a : Structure I) : SameLevels a a
  | pair (i j : I) : SameLevels (.pair j i) (.pair i j)
  | merge {a b c d : Structure I} (v : SameLevels a b) (w : SameLevels c d) :
      SameLevels (.merge a c) (.merge b d)
  | raise {a b : Structure I} (v : SameLevels a b) (l : ℤ) :
      SameLevels (.stretchBy l a) (.stretchBy l b)

theorem SameLevels.same (h : SameLevels α β) : Equivalent α β := by
  induction h with
  | refl => exact .refl _
  | pair i j => exact .pair i j
  | merge _ _ h g => exact h.merge g
  | raise _ l h => exact h.raise l

set_option maxHeartbeats 600000 in
theorem Routed.orient_levels (c : Routed κ recall r o α π p s P₀ A₀)
    (u : α.Pairs (fun i j => R i j ∨ R j i)) (d : ∀ i, s i % 2 = 1) :
    ∃ β Q₀, SameLevels α β ∧ β.Pairs R ∧
      Routed κ recall r o β π p s Q₀ A₀ ∧ generatedBy P₀ = generatedBy Q₀ := by
  induction c with
  | void => exact ⟨_,_,.refl _,trivial,.void,rfl⟩
  | @pair o i j π p s n h e =>
    rcases (show R j i ∨ R i j from u) with v|v
    · exact ⟨_,_,.refl _,v,.pair n h e,rfl⟩
    have t : ({i,j} : Set I) = {j,i} := by ext;simp [or_comm]
    exact ⟨_,_,.pair i j,v,.pair n.symm (by rw [t];exact h) e,swap_heads _ _ _ _⟩
  | merge _ _ g f y =>
    obtain ⟨a,P₂,v,h,k,b⟩ := f u.1 d
    obtain ⟨a',Q,v',h',k',b'⟩ := y u.2 d
    rw [← v.same.nodes] at k'
    exact ⟨_,_,v.merge v',⟨h,h'⟩,.merge k k' (by rw [v.same.zone,v'.same.zone];exact g),
      combine_same b b'⟩
  | @raise o α π p s P₀ B l j v h A _ pos held a g off cross small range all entry read ih =>
    obtain ⟨β,Q,y,w,k,m⟩ := ih u d
    refine ⟨_,_,y.raise l,w,.raise k pos (by rw [y.same.zone];exact held) a g
      (by rw [y.same.zone];exact off) (y.same.blank cross)
      (by rw [y.same.zone];exact small) range ?_ ?_ ?_,raise_same m⟩
    · intro t z
      rw [y.same.zone]
      exact realize_same m k.kept.taped.built.good.sound d g a z (all t z)
    · rw [y.same.nodes,y.same.zone]; exact entry
    rw [y.same.nodes,y.same.zone];exact read
  | adjust _ a b ih =>
    obtain ⟨β,Q,y,w,k,m⟩ := ih u a
    exact ⟨_,_,y,w,.adjust k a (by rw [y.same.zone];exact b),m⟩

end Spin

end NR53.Wedge
