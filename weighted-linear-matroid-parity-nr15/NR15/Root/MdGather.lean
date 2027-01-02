import NR15.Root.MdNode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}

/-- A new suspended frontier records old postorder numbers. No former
virtual site can be reached without first entering a newly frozen node. -/
inductive Gather (Γ : V → Upper (Fin n)) (slot : V → ℕ) (time : V → ℤ) :
    ℕ → Upper (Fin n) → Upper (Fin n) → Finset V → Prop
  | plain {o : ℕ} (β : Spin.Structure (Fin n)) :
      Gather Γ slot time o (.real β) (.real β) ∅
  | freeze {o : ℕ} (g : V) (key : slot g = o + (Γ g).nodes) :
      Gather Γ slot time o (.cut (time g) (Γ g).full) (.rise (time g) (Γ g)) {g}
  | merge {o : ℕ} {d₁ d₂ c₁ c₂ : Upper (Fin n)} {S T : Finset V}
      (left : Gather Γ slot time o c₁ d₁ S)
      (right : Gather Γ slot time (o + d₁.nodes) c₂ d₂ T)
      (apart : Disjoint S T) :
      Gather Γ slot time o (.merge c₁ c₂) (.merge d₁ d₂) (S ∪ T)
  | rise {o : ℕ} {c d : Upper (Fin n)} {S : Finset V} (l : ℤ)
      (inside : Gather Γ slot time o c d S) :
      Gather Γ slot time o (.rise l c) (.rise l d) S

namespace Gather

variable (v : Gather Γ slot time o c d S₀)
include v

theorem filling : Fills Γ c d S₀ := by
  induction v with
  | plain β => exact .real β
  | freeze g => exact .cut rfl
  | merge _ _ z a b => exact .merge a b z
  | rise _ _ z => exact .rise z

theorem same : c.full = d.full := by
  induction v with
  | plain | freeze => rfl
  | merge _ _ _ a b => rw [Upper.full,Upper.full,a,b]
  | rise _ _ z => rw [Upper.full,Upper.full,z]

theorem every (a : g ∈ S₀) :
    o+(Γ g).nodes ≤ slot g ∧ slot g < o+d.nodes ∧ c.Site (time g) (Γ g).full := by
  induction v with
  | plain => simp at a
  | @freeze o h e =>
    obtain rfl := mem_singleton.mp a
    simp [e,Upper.Site,Upper.nodes]
  | merge _ _ _ u v =>
    rw [Upper.nodes]
    rcases mem_union.mp a with m|m
    · obtain ⟨f,t,s⟩ := u m
      exact ⟨f,by omega,.inl s⟩
    obtain ⟨f,t,s⟩ := v m
    exact ⟨by omega,by omega,.inr s⟩
  | rise _ _ u =>
    obtain ⟨f,t,s⟩ := u a
    rw [Upper.nodes]
    exact ⟨f,by omega,s⟩

theorem section_of {c₁ : V} (a : g ∈ S₀) (z : d.Separate) (b : c₁ ∈ S₀)
    (diff : g ≠ c₁) : Disjoint (Γ g).zone (Γ c₁).zone := by
  induction v with
  | plain => simp at a
  | freeze h => exact False.elim (diff ((mem_singleton.mp a).trans (mem_singleton.mp b).symm))
  | @merge o d₁ d₂ c d _ _ l h q u v =>
    obtain ⟨x,y,s⟩ := z
    have t := s
    rw [← l.filling.zone,← h.filling.zone] at t
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact u a x b
    · exact t.mono ((l.filling.subset a).trans c.hidden_subset)
        ((h.filling.subset b).trans d.hidden_subset)
    · exact t.symm.mono ((h.filling.subset a).trans d.hidden_subset)
        ((l.filling.subset b).trans c.hidden_subset)
    exact v a y b
  | rise _ _ u => exact u a z b

theorem uniform (q : d.uniform χ) :
    c.uniform χ ∧ ∀ g ∈ S₀, (Γ g).uniform χ := by
  induction v with
  | plain => exact ⟨q,by simp⟩
  | freeze => exact ⟨trivial,by simpa [Upper.uniform] using q⟩
  | merge _ _ _ u v =>
    obtain ⟨x,g⟩ := u q.1
    obtain ⟨y,h⟩ := v q.2
    exact ⟨⟨x,y⟩,fun i m => (mem_union.mp m).elim (g i) (h i)⟩
  | rise _ _ u => exact u q

theorem descendant_pairs {R : Fin n → Fin n → Prop} (q : d.full.Pairs R)
    (a : g ∈ S₀) : (Γ g).full.Pairs R := by
  induction v with
  | plain => simp at a
  | freeze =>
    obtain rfl := mem_singleton.mp a
    exact q
  | merge _ _ _ u v =>
    exact (mem_union.mp a).elim (u q.1) (v q.2)
  | rise _ _ u => exact u q a

theorem descendant_spine {r : Fin n → Fin n}
    (q : Spine d r θ π χ) (a : g ∈ S₀) : Spine (Γ g) r θ π χ := by
  induction v with
  | plain => simp at a
  | freeze =>
    obtain rfl := mem_singleton.mp a
    exact Spine.rise.mp q
  | merge _ _ _ u v =>
    exact (mem_union.mp a).elim (u ⟨q.labels.1,q.leaves.1,q.lasting.1⟩)
      (v ⟨q.labels.2,q.leaves.2,q.lasting.2⟩)
  | rise _ _ u => exact u (Spine.rise.mp q) a

end Gather
end NR53.Wedge.Spin.Deferred.Nested
