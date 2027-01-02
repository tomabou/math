import NR15.Root.MdCyclePartial
import NR15.Root.MdQuietMerge
import NR15.Flag.MZRules
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}


open NR15.Cedar NR15.Laurel NR15.Root.Migrate NR15.Root.Weave
open NR15.Flag.Macro.Migrate NR53.Repair.Actual
variable [NeZero n] {κ ω : Replace.Packet F} {s₀ : Fin n → Bool}
  {b₀ : Postorder.Split.Table} {b₁ b₂ : Mem ℕ}
local notation "source" => replica n π κ
local notation "fresh" => replica n (π ∘ e) ω

theorem partial_data (w : NR15.Flag.Macro.Migrate.Trace n s₀ κ ω e b₀ b₁ b₂)
    (r : NR15.Root.Weave.Rated n κ c.zone π) (sc : NR15.Root.Migrate.Complete n (source))
    (fr : UpperFrame e.toEmbedding c d)
    (ord : ∀ i j, i ∉ d.hidden → j ∉ d.hidden → (e i < e j ↔ i < j))
    (q : Upper.Kept (orderTag n ω).Known true 0 d ρ (π ∘ e) τ χ Q A₀)
    (count : ω.1 = d.nodes)
    (sorted : NR15.Canopy.Sorted n κ) :
    Partial n (fresh) (Colors.openSlots n (fresh) d) := by
  have v : Upper.Kept (Refill.tag (fresh) n).Known true 0 d ρ (π ∘ e) τ χ Q A₀ := q
  have cut (i : Fin n) (_ : i ∈ d.zone) : (π ∘ e) i = (fresh).table.2 i.val :=
    by symm; exact dite_eq_left i.isLt
  have k₀ : NR15.Cedar.Marked n κ κ.1 := ⟨sorted,fun k b =>
    ⟨_,(sc.law k b).inside,(sc.law k b).pin⟩⟩
  have stable (i j : Fin n) (p : e i ∉ c.hidden) (q : e j ∉ c.hidden) :=
    ord i j (mt fr.hidden.mp p) (mt fr.hidden.mp q)
  have calm (k) (t : k ∈ Colors.openSlots n (fresh) d) :
      NR15.Pine.Calm ((fun i => i ∈ c.hidden) ∘ e) (Old.area n ω k) :=
    fun i u a => Set.disjoint_left.mp t.2 u (fr.hidden.mpr a)
  refine ⟨?_,?_,?_,?_⟩
  · intro j h
    exact NR15.Root.Labels.laws v.taped (by intro i y;omega) cut
      (Nat.zero_le _) (by rw [Nat.zero_add,← count];exact h)
  · intro i k h b t
    have span := v.taped.span
    rw [Nat.zero_add,←count] at span
    exact (span.nested i k (Nat.zero_le _) h.le b).resolve_right (fun x => t (Set.disjoint_left.mpr x))
  · intro k t
    have h := w.rebase (y₀:=fresh) r rfl (fun i _ => dite_eq_left i.isLt)
    exact ⟨h.wins t.1 stable (calm _ t) (w.available t.1),
      NR15.Root.Labels.narrow v.taped (by intro i y;omega) cut rfl
        (Nat.zero_le _) (by rw [Nat.zero_add,←count];exact t.1)⟩
  intro k t
  exact w.earlier stable t.1 (calm _ t) (NR15.Pine.fromSorted k₀).2
end NR53.Wedge.Spin.Deferred.Nested.Cycle
