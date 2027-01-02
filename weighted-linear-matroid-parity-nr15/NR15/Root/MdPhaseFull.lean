import NR15.Root.MdPhaseGate
import NR15.Root.MdPhaseTicket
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
include zd glob
variable (en : LedgerAt src.tape B t₂)
include en

include u₀ in
theorem amount_full :
    ∑ i ∈ range dst.count, NR15.Height.tally (γ₀) cut i ≤
      32*(Δ.card : ℤ)+5*(Fintype.card V * ((t₂:ℤ)+1)) := by
  have h : Bridge (β₁) (γ₀) (d₁) cut (fun i => i ∈ walls) := by
    refine ⟨?_,fun k => w.bound₁,?_,?_,?_,?_⟩
    · intro i a j b z
      have e : x₁.total = src.count+low.count := w.paint.size
      exact Nat.add_left_cancel (w.paint.single (src.count+i) (by
        change i < low.count at a;omega) (src.count+j) (by
        change j < low.count at b;omega) z)
    · intro i a r
      obtain ⟨g,q⟩ := w.packet_of_small a
      exact Set.ext_iff.mp (w.belowArea q).symm r
    · intro i a b r
      rcases w.located a with ⟨l,v,rfl,_⟩|⟨g,l,v,rfl,_⟩
      · exact (r (w.active_in u₀ v b)).elim
      exact ⟨l,w.maps.leg v,rfl⟩
    · intro i a b r
      obtain ⟨g,q⟩ := w.packet_of_small a
      exact w.lift_data zd q (w.strict_in q r)
    intro i a b r j t
    obtain ⟨g,q⟩ := w.packet_of_small a
    exact w.lift_edge q (w.strict_in q r) t
  refine h.total.trans (add_le_add (glob (regraded _ _ _) (h.support u₀)) ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by decide)
  have charge : ((walls).card:ℤ) ≤ Fintype.card V * ((t₂:ℤ)+1) := by
    exact_mod_cast charge_gate en
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) charge
  exact fun i q => (@mem_filter ℕ (fun i => i ∈ walls) (fun _ => Classical.propDecidable _) _ _).mp q |>.2

theorem ticket_full :
    NR15.Root.Tidy.Invoice n dst.tape (fun i => i ∈ Δ)
      (32*Δ.card+5*(Fintype.card V*(t₂+1))) := by
  refine ⟨Δ.toList,fun i => mem_toList.mpr,?_⟩
  intro e m
  have q : {i | i ∈ Δ.toList} = (↑Δ : Set (Fin n)) := Set.ext fun i => mem_toList
  rw [q] at m
  simpa using w.amount_full zd m glob en

end Colors
end NR53.Wedge.Spin.Deferred.Nested
