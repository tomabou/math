import NR15.Root.MdAward
import NR15.Root.MdEntry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)


open Columns Branched


open Refill
variable {r₁ : Fin m → Fin m}


variable {r₂ : Fin m → Fin m}

theorem free_names {L : Set (Fin m)}
    (w : β.Pairs (localName r₂))
    (old : ∀ i ∉ L, r₁ i = r₂ i)
    (maps : ∀ i ∈ L, r₁ i ∈ L)
    (e : Disjoint β.zone L) :
    β.Pairs (localName r₁) := by
  induction β with
  | void => trivial
  | pair j i =>
    have d : j ∉ L := Set.disjoint_left.mp e (by simp [Spin.Structure.zone])
    have t : i ∉ L := Set.disjoint_left.mp e (by simp [Spin.Structure.zone])
    refine ⟨(old j d).trans w.1,(old i t).trans w.2.1,fun k u => ?_⟩
    have hk : k ∉ L := fun p => d (u ▸ maps k p)
    exact w.2.2 k ((old k hk).symm.trans u)
  | merge _ _ a b =>
    exact ⟨a w.1 (e.mono_left Set.subset_union_left),b w.2 (e.mono_left Set.subset_union_right)⟩
  | stretchBy _ _ a => exact a w e

theorem Spine.ordinary (a : Spine c r₂ ρ π χ) (sep : c.Separate)
    (z : realPart β c) :
    β.Pairs (localName r₂) ∧ β.EvenFees π ∧ Disjoint β.zone c.hidden ∧ β.zone ⊆ c.zone := by
  induction c with
  | real α =>
    change β = α at z
    subst α
    exact ⟨a.labels,a.leaves,disjoint_bot_right,Set.Subset.rfl⟩
  | cut => exact False.elim z
  | merge x y u v =>
    obtain ⟨p,q,d⟩ := sep
    change realPart β x ∨ realPart β y at z
    rcases z with z|z
    · obtain ⟨h,w,t,b⟩ := u ⟨a.labels.1,a.leaves.1,a.lasting.1⟩ p z
      exact ⟨h,w,Set.disjoint_union_right.mpr ⟨t,d.mono b y.hidden_subset⟩,
        b.trans Set.subset_union_left⟩
    obtain ⟨h,w,t,b⟩ := v ⟨a.labels.2,a.leaves.2,a.lasting.2⟩ q z
    exact ⟨h,w,Set.disjoint_union_right.mpr ⟨d.symm.mono b x.hidden_subset,t⟩,
      b.trans Set.subset_union_right⟩
  | rise _ _ u => exact u ⟨a.labels,a.leaves,a.lasting⟩ sep z

theorem Fills.resume (a : Fills Γ c d S₀)
    (areas : ∀ g, Spine (Γ g) r₁ θ π₀ B.side)
    (actual : Spine c r₂ ρ π χ)
    (sep : c.Separate)
    (old : ∀ i ∉ c.hidden, r₁ i = r₂ i)
    (maps : ∀ i ∈ c.hidden, r₁ i ∈ c.hidden) :
    Spine d r₁ θ (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) := by
  refine a.spine areas (π:=π) (χ:=χ) ?_ _ _ (fun i _ => ⟨rfl,rfl⟩) sep
  intro β h
  obtain ⟨f,g,t,u⟩ := actual.ordinary sep h
  exact ⟨free_names f old maps t,g⟩

theorem Fills.resume_move (v : Upper.Align.Motion c a₁) (a : Fills Γ a₁ d univ)
    (areas : ∀ g, Spine (Γ g) r₁ θ π₀ B.side)
    (actual : Spine c r₂ ρ π χ)
    (sep : a₁.Separate)
    (old : ∀ i ∉ c.hidden, r₁ i = r₂ i)
    (maps : ∀ i ∈ c.hidden, r₁ i ∈ c.hidden) :
    Spine d r₁ θ (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ) := by
  rw [v.props.2.1] at old maps
  have h := a.resume areas ((Spine.switch v).mp actual) sep old maps
  rwa [blended v,blended v] at h

end NR53.Wedge.Spin.Deferred.Nested
