import FastLDMI.Global.Tape.Expose
import FastLDMI.Tier.Return
import FastLDMI.Forward.Pivot

/-! # Pivoting under an arbitrary rectangular embedding -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {J : Finset V} {X : Matrix U V K} {ι : V → U}
    {i₀ : V} {j : U} {F G : Matrix V V K}

theorem table_alt (h : Alt F) (X : Matrix U V K) : Alt (table X F) := by
  rw [table,Matrix.mul_assoc,← Arms.gram_eq]
  exact Arms.gram_alt X h

theorem table_neg (X : Matrix U V K) (F : Matrix V V K) :
    table X (-F) = -table X F := by simp [table]

theorem table_pivot (h : Bare J ι X) (p : Pivot F J G) :
    Pivot (table X F) (J.image ι) (table X G) := by
  intro x
  change (X * G * Xᵀ) *ᵥ (swapOn (J.image ι) x ((X * F * Xᵀ) *ᵥ x)) =
    swapOn (J.image ι) ((X * F * Xᵀ) *ᵥ x) x
  have u : G *ᵥ swapOn J (Xᵀ *ᵥ x) (F *ᵥ (Xᵀ *ᵥ x)) =
      swapOn J (F *ᵥ (Xᵀ *ᵥ x)) (Xᵀ *ᵥ x) := p _
  simp only [← mulVec_mulVec,h.lower,u,h.upper]

theorem table_reg (h : Bare J ι X) (p : Pivot F J G) (t : Alt F) (q : Alt G) :
    Reg (table X F) (J.image ι) := by
  have b := ((table_pivot h p).reg (table_alt t X) (table_alt q X) ∅).mp
    (reg_empty _)
  rwa [show (J.image ι) ∆ ∅ = J.image ι by ext; simp [mem_symmDiff]] at b

variable {u H₀ a₁ N : ℕ} {B C ε S₀ R₀ : ℝ} {b : MM.Kernels}
    (rt : Redo.Scale b ε S₀ R₀ B C e.len e.len N H₀ M u a₁)

include rt in
theorem real_pivot (h : Bare J ι X) (p : Pivot F J G) (t : Alt F) (q : Alt G) :
    (Forward.pivot e b (table X F) (J.image ι)).Ensures (· = table X G)
      (96*(e.len+1)^2+Forward.pivotCost B C ε N e.len J.card M u .short) := by
  have b₀ := Forward.pivot_spec (v:=e) rt (table_alt t X) (table_reg h p t q) .short
  rw [card_image_of_injective _ h.inj] at b₀
  exact b₀.post fun _ r =>
    Tier.pivot_unique r.2 (table_alt t X) r.1 (table_pivot h p)

end
end FastLDMI.Global.Tape
