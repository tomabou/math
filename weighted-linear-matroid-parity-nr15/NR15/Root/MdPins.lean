import NR15.Root.MdColumns
import NR15.Root.MdShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}


theorem Labels.renamed_back {root' ρ' : Fin n → Fin n}
    (t : Labels root ρ c) (w : ∀ i ∈ c.hidden, root' i = ρ' i)
    (z : ∀ i ∈ c.zone, i ∉ c.hidden → root' i = root i)
    (eq : ∀ i j, root' i = root' j ↔ root i = root j)
    (b : c.Separate) :
    Labels root' ρ' c := by
  induction c with
  | real => exact rename_real t (fun i h => z i h (fun q => q.elim)) eq
  | cut => exact fun j h => ⟨w j h,fun k => ((t j h).2 k).trans (eq k j).symm⟩
  | merge a c x y =>
    obtain ⟨t₁,t₂,d⟩ := b
    refine ⟨x t.1 (fun i h => w i (.inl h)) ?_ t₁,y t.2 (fun i h => w i (.inr h)) ?_ t₂⟩
    · intro i m n
      exact z i (.inl m) (fun h => n ((show _ ∨ _ from h).resolve_right
        (fun g => Set.disjoint_left.mp d m (c.hidden_subset g))))
    · intro i m n
      exact z i (.inr m) (fun h => n ((show _ ∨ _ from h).resolve_left
        (fun g => Set.disjoint_left.mp d (a.hidden_subset g) m)))
  | rise _ _ t₁ => exact t₁ t w z b

namespace Repoint
variable {y : Input} {ρ' : Fin n → Fin n} {Z : List (Fin n)}
theorem InputOK.after (u : InputOK y root c Z) (t : Labels root ρ c)
    (m : c.Changed ρ ρ' Z) (b : c.Separate) :
    ∃ root' : Fin n → Fin n, Labels root' ρ' c ∧
      (∀ i : Fin n, labels y i.val = (root' i).val) ∧
      (∀ i, root' (root' i) = root' i) ∧
      (∀ i, root (root' i) = root i) ∧
      (∀ i ∉ c.hidden, root' i = root i) := by
  classical
  let root' := fun i => if i ∈ c.hidden then ρ' i else root i
  have h (i) (d : i ∈ c.hidden) : root' i = ρ' i := ite_eq_left d
  have g (i) (d : i ∉ c.hidden) : root' i = root i := ite_eq_right d
  have agree (i : Fin n) : labels y i.val = (root' i).val := by
    by_cases d : i ∈ c.hidden
    · rw [h i d];exact u.on t m d
    rw [g i d];exact u.off t m d
  have same (i) : root (root' i) = root i := by
    by_cases d : i ∈ c.hidden
    · rw [h i d];exact (t.cut_at m d).2.1
    rw [g i d];exact u.id i
  have eq (i j) : root' i = root' j ↔ root i = root j := by
    constructor
    · intro k
      exact (same i).symm.trans ((congrArg root k).trans (same j))
    intro k
    apply Fin.ext
    rw [← agree,← agree,labels,tab_in _ _ (i.isLt.trans_eq u.width.symm),
      tab_in _ _ (j.isLt.trans_eq u.width.symm)]
    simp only [atName,u.key,k]
  exact ⟨root',t.renamed_back h (fun i _ d => g i d) eq b,agree,
    fun i => (eq _ _).mpr (same i),same,g⟩

end Repoint
end NR53.Branched.Refill
end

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

structure Spine (c : Upper (Fin m)) (r₁ ρ : Fin m → Fin m) (π χ : Fin m → ℤ) : Prop where
  labels : Refill.Labels r₁ ρ c
  leaves : c.FitsLeaves π χ
  lasting : c.Lasting ρ χ

theorem Spine.congr (w : Spine c r₁ ρ π χ) (h : ∀ i ∈ c.zone, π i = π₁ i ∧ χ i = χ₂ i) :
    Spine c r₁ ρ π₁ χ₂ := by
  refine ⟨w.labels,w.leaves.congr h,?_⟩
  have t := w.lasting
  clear w
  induction c with
  | real => trivial
  | cut _ a =>
    intro k f
    obtain ⟨i,b,u⟩ := t k f
    refine ⟨i,b,?_⟩
    simpa only [edge,switch,(h i b).2] using u
  | merge c d x y =>
    exact ⟨x (fun i h' => h i (.inl h')) t.1,y (fun i h' => h i (.inr h')) t.2⟩
  | rise _ _ x => exact x h t

theorem Spine.rise :
    Spine (.rise l c) r₁ θ π χ ↔ Spine c r₁ θ π χ :=
  ⟨fun t => ⟨t.labels,t.leaves,t.lasting⟩,fun t => ⟨t.labels,t.leaves,t.lasting⟩⟩

theorem Spine.switch (a : Upper.Align.Motion c d) :
    Spine c r₁ θ π χ ↔ Spine d r₁ θ π χ := by
  induction a with
  | stay => rfl
  | next _ _ a b => exact a.trans b
  | @join a b c d _ _ x y =>
    constructor
    · rintro ⟨⟨g,h⟩,⟨i,j⟩,⟨k,l⟩⟩
      obtain ⟨a,b,c⟩ := x.mp ⟨g,i,k⟩
      obtain ⟨d,e,f⟩ := y.mp ⟨h,j,l⟩
      exact ⟨⟨a,d⟩,⟨b,e⟩,⟨c,f⟩⟩
    rintro ⟨⟨g,h⟩,⟨i,j⟩,⟨k,l⟩⟩
    obtain ⟨a,b,c⟩ := x.mpr ⟨g,i,k⟩
    obtain ⟨d,e,f⟩ := y.mpr ⟨h,j,l⟩
    exact ⟨⟨a,d⟩,⟨b,e⟩,⟨c,f⟩⟩
  | lift _ a => exact rise.trans (a.trans rise.symm)
  | unit _ => exact ⟨fun v => ⟨⟨trivial,v.labels⟩,⟨trivial,v.leaves⟩,⟨trivial,v.lasting⟩⟩,
      fun v => ⟨v.labels.2,v.leaves.2,v.lasting.2⟩⟩
  | rotate =>
    exact ⟨fun v => ⟨and_assoc.mpr v.labels,and_assoc.mpr v.leaves,and_assoc.mpr v.lasting⟩,
      fun v => ⟨and_assoc.mp v.labels,and_assoc.mp v.leaves,and_assoc.mp v.lasting⟩⟩
  | trade =>
    exact ⟨fun v => ⟨and_right_comm.mp v.labels,and_right_comm.mp v.leaves,and_right_comm.mp v.lasting⟩,
      fun v => ⟨and_right_comm.mp v.labels,and_right_comm.mp v.leaves,and_right_comm.mp v.lasting⟩⟩


def realPart (β : Spin.Structure (Fin m)) : Upper (Fin m) → Prop
  | .real a => β = a
  | .cut .. => False
  | .merge c d => realPart β c ∨ realPart β d
  | .rise _ c => realPart β c

theorem Fills.spine (a : Fills Γ c d S₀)
    (areas : ∀ g, Spine (Γ g) r₁ θ π₀ B.side)
    (free : ∀ {β}, realPart β c → β.Pairs (localName r₁) ∧ β.EvenFees π)
    (π₁ χ₂ : Fin m → ℤ)
    (eq : ∀ i ∈ c.zone, π₁ i = blend (.refl _) c π₀ π i ∧ χ₂ i = blend (.refl _) c B.side χ i)
    (sep : c.Separate) : Spine d r₁ θ π₁ χ₂ := by
  induction a with
  | real a =>
    have f := free (β:=a) rfl
    refine Spine.congr (π:=π) (χ:=χ) ⟨f.1,f.2,trivial⟩ ?_
    intro i h
    simpa [blend,Upper.hidden] using And.intro (eq i h).1.symm (eq i h).2.symm
  | @cut l β g h =>
    apply Spine.rise.mpr
    apply (areas g).congr
    intro i w
    have y : i ∈ β.zone := h.symm ▸ w
    have x := eq i y
    simpa [blend,Upper.hidden,y] using And.intro x.1.symm x.2.symm
  | @merge c d e f S T _ _ _ y z =>
    obtain ⟨t,u,v⟩ := sep
    have w₁ := y (fun h => free (.inl h)) (fun i x => by
      have d' : i ∉ d.hidden := fun z => Set.disjoint_left.mp v x (d.hidden_subset z)
      simpa [blend,Upper.hidden,d'] using eq i (.inl x)) t
    have w₂ := z (fun h => free (.inr h)) (fun i x => by
      have d' : i ∉ c.hidden := fun z => Set.disjoint_left.mp v (c.hidden_subset z) x
      simpa [blend,Upper.hidden,d'] using eq i (.inr x)) u
    exact ⟨⟨w₁.labels,w₂.labels⟩,⟨w₁.leaves,w₂.leaves⟩,⟨w₁.lasting,w₂.lasting⟩⟩
  | rise _ h => exact Spine.rise.mpr (h free eq sep)

end NR53.Wedge.Spin.Deferred.Nested
