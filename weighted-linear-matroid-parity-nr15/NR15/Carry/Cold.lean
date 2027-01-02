import NR15.Carry.Above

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

variable (contact : Touches (orderTag n dst.tape) cut (Λ ∪ ↑Δ)) (clear : Disjoint Λ c.hidden)
 (open₀ : ∀ k < src.count, cut (displace x₁ k) ≠ none → ¬paid (displace x₁ k) →
   ∃ i ∈ Λ, i ∈ arm n src k)
 (strict₀ : ∀ g k, k ∈ Agenda.packet (skeleton Γ) base g → cut (displace x₁ (src.count+k)) ≠ none → ¬paid (displace x₁ (src.count+k)) →
   k < base g+(skeleton Γ g).nodes)

include zd strict₀ in
theorem cold_tally (h : k < low.count) :
    NR15.Height.tally (γ₀) cut (d₁ k) - (if paid (d₁ k) then (5:ℤ) else 0) ≤
      NR15.Height.tally (β₁) (cut ∘ (d₁)) k := by
  have s : (cut ∘ (d₁)) k = cut ((d₁) k) := rfl
  by_cases e : cut ((d₁) k) = none
  · rw [idle _ e,idle _ (s.trans e)]
    split <;> omega
  by_cases f : paid ((d₁) k)
  · rw [ite_eq_left f,NR15.Height.tally,NR15.Height.tally]
    have := (meet_bound (cut ((d₁) k)) (beginAt (γ₀) ((d₁) k)) (lengthAt (γ₀) ((d₁) k))).2
    have := (meet_bound ((cut ∘ (d₁)) k) (beginAt (β₁) k) (lengthAt (β₁) k)).1
    split_ifs <;> omega
  obtain ⟨g,q⟩ := w.packet_of_small h
  have st := strict₀ g k q e f
  obtain ⟨a,b⟩ := w.lift_data zd q st
  rw [ite_eq_right f,sub_zero,NR15.Height.tally,NR15.Height.tally,s,a,b]
  have z : linked (γ₀) cut ((d₁) k) → linked (β₁) (cut ∘ (d₁)) k := by
    rintro (x|⟨j,y,x₀⟩)
    · exact (e x).elim
    obtain ⟨l,r,rfl⟩ := w.lift_edge q st y
    refine .inr ⟨l,r,?_⟩
    rw [s,← b];exact x₀
  split_ifs <;> first | omega | tauto


include contact clear in
theorem cold_near : Touches (β₁) (cut ∘ (d₁)) (↑Δ) := by
  intro k h e
  obtain ⟨i,b,q⟩ := contact _ (w.bound₁ h) e
  obtain ⟨g,a⟩ := w.packet_of_small h
  have p : i ∈ arm n low k := by
    change i ∈ Old.area n low.tape k
    rw [w.belowArea a]
    exact q
  refine ⟨i,?_,p⟩
  exact b.resolve_left (fun c => Set.disjoint_left.mp clear c (w.enclosed a p))

end Colors
end NR53.Wedge.Spin.Deferred.Nested
