import NR15.Root.MdSoundFinal
import NR15.Root.MdFrame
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



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive

open Agenda
variable [NeZero n] {ω κ₁ : Replace.Packet F} {log : Binder F}
  {x : Folio F} {j t : ℕ} {bits : Fin n → Bool} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)


theorem Silent.find (q : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (h : g ∈ S₀) : Lock μ (start g) (Γ g) θ π χ (time g) (cards g) := by
  induction q with
  | void => simp at h
  | chosen _ v => exact mem_singleton.mp h ▸ v
  | merge _ _ _ _ a b => exact (mem_union.mp h).elim a b

theorem Silent.locate (q : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
    (a : o ≤ i) (b : i < o+c.nodes) :
    ∃ g ∈ S₀, start g ≤ i ∧ i ≤ start g+(Γ g).nodes := by
  induction q with
  | void =>
    simp only [Upper.nodes,Spin.Structure.nodes] at b
    omega
  | chosen g =>
    rw [Upper.nodes] at b
    exact ⟨g,mem_singleton_self _,a,by omega⟩
  | @merge o c d S T P Q G H _ _ _ _ l r =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    by_cases h : i < o+c.nodes
    · obtain ⟨g,y,z⟩ := l a h
      exact ⟨g,mem_union_left _ y,z⟩
    obtain ⟨g,y,z⟩ := r (not_lt.mp h) b
    exact ⟨g,mem_union_right _ y,z⟩

structure Sectors (B : Base V n) (Γ : V → Upper (Fin n))
    (start : V → ℕ) (ω : Replace.Packet F) : Prop where
  last : ∀ g, start g+(Γ g).nodes < ω.1
  label : ∀ g, (ω.2.1.2 (start g+(Γ g).nodes)).1 = (B.axis g).val
  zone : ∀ g i, (orderTag n ω).zone (start g+(Γ g).nodes) i ↔ i ∈ B.area g
  inside : ∀ g, ∀ t, start g ≤ t → t ≤ start g+(Γ g).nodes →
    ∀ i, (orderTag n ω).zone t i → i ∈ B.area g
  seen : ∀ t < ω.1, ∃ g, start g ≤ t ∧ t ≤ start g+(Γ g).nodes

theorem Silent.sectors
    (q : Silent (orderTag n ω) θ π χ Γ start time cards 0 c univ Q A₀)
    (len : ω.1 = c.nodes) (view : ∀ g, (Γ g).zone = B.area g)
    (name : ∀ g, (cards g).axis = B.axis g) :
    Sectors B Γ start ω := by
  have endAt (g) := q.find (mem_univ g)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := endAt g
    exact y.valid
  · intro g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := endAt g
    rw [← name g]
    exact y.pin
  · intro g i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,_⟩ := endAt g
    rw [← view g]
    exact y.area i
  · intro g t h l i b
    have k := (endAt g).kept.taped.span
    rw [Upper.nodes] at k
    rw [←view]
    exact k.inside _ h (by omega) i b
  intro i h
  obtain ⟨g,_,z⟩ := q.locate (i:=i) (Nat.zero_le _) (by rwa [zero_add,←len])
  exact ⟨g,z⟩

end NR53.Wedge.Spin.Deferred.Nested
