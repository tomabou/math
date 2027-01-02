import NR15.Carry.Hold
import NR15.Carry.Cold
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
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}

namespace Colors
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
include w

open NR15.Height NR15.Root.Phase NR15.Tier.Track NR15.Root.Slice Cut
local notation "α₀" => (orderTag n src.tape)
local notation "β₀" => (orderTag n low.tape)
local notation "γ₀" => (orderTag n dst.tape)
local notation "β₁" => (NR15.Root.Phase.shifted (β₀) π₀ Δ)
local notation "d₁" => (fun o => displace x₁ (src.count + o))
local notation "rt" => (base g+Spin.Structure.nodes (skeleton Γ g))

open Circuit
variable (zd : dst.tape = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
  {t₂ : ℕ} {cut : ℕ → Option ℤ} {paid : ℕ → Prop}
variable    (u₀ : Touches (orderTag n dst.tape) cut (↑Δ))

variable (glob : NR53.Recovery.Mid.Fir.Fast.Global (orderTag n low.tape) π₀ Δ)
local notation "walls" => (gates src.tape B x₁ base Γ)

variable {Λ : Set (Fin n)} {T₀ : ℕ}
local notation "d₀" => displace x₁


local notation "held" => holdAt x₁ n src.tape Λ cut

variable (nt : NestedFile n src)
 (contact : Touches (orderTag n dst.tape) cut (Λ ∪ ↑Δ)) (clear : Disjoint Λ c.hidden)
 (open₀ : ∀ k < src.count, cut (displace x₁ k) ≠ none → ¬paid (displace x₁ k) →
   ∃ i ∈ Λ, i ∈ arm n src k)
 (strict₀ : ∀ g k, k ∈ Agenda.packet (skeleton Γ) base g → cut (displace x₁ (src.count+k)) ≠ none → ¬paid (displace x₁ (src.count+k)) →
   k < base g+(skeleton Γ g).nodes)

include nt zd glob strict₀ open₀ contact clear in
theorem jointly (k₀ : ∑ k ∈ range src.count, NR15.Height.tally (α₀) (held) k ≤ (T₀:ℤ)) :
    ∑ k ∈ range dst.count, NR15.Height.tally (γ₀) cut k ≤
      T₀+32*(Δ.card:ℤ)+5*((range dst.count).filter paid).card := by
  let p := fun k => NR15.Height.tally (γ₀) cut k - (if paid k then (5:ℤ) else 0)
  have v : ∑ k ∈ range dst.count, p k ≤ T₀+32*(Δ.card:ℤ) := by
    rw [w.ranges]
    refine add_le_add (le_trans ?_ k₀) (le_trans ?_
      (glob (regraded _ _ _) (w.cold_near contact clear)))
    · exact sum_le_sum fun k h => w.top_tally zd nt open₀ (mem_range.mp h)
    exact sum_le_sum fun k h => w.cold_tally zd strict₀ (mem_range.mp h)
  simp only [p,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at v
  rw [sub_le_iff_le_add,mul_comm _ (5:ℤ)] at v
  exact v

theorem hot_active (h : o < src.count) (m : cut (d₀ o) ≠ none)
    (e : ¬∃ i ∈ Λ, i ∈ arm n src o)
    (all₀ : Touches (γ₀) cut (Λ ∪ ↑Δ)) :
    ∃ i ∈ arm n src o, i ∈ c.hidden := by
  obtain ⟨i,p,q⟩ := all₀ _ (w.bound₀ h) m
  change i ∈ Old.area n dst.tape _ at q
  rw [← w.top_area h] at q
  exact ⟨i,q,w.source _ (p.resolve_left fun v => e ⟨i,v,q⟩)⟩

end Colors
end NR53.Wedge.Spin.Deferred.Nested
