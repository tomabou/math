import NR15.Root.MdPhaseDue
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
  {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool} {cut : ℕ → Option ℤ} {paid : ℕ → Prop}
local notation "th" => NR15.Root.Slice.sort N₂ H₂ b₀
local notation "expensive" => heavy n dst.tape u₂ (th)
variable (depth : Deep (Cut.big (NR15.Root.Slice.sort N₂ H₂ b₀) (Bands.colors n f)) c)
   (bits : Bands.colors n u₂ = s')
   (u₀ : Touches (orderTag n dst.tape) cut (↑Δ))
   (allow : ∀ k < dst.count, cut k ≠ none → ¬paid k → ¬heavy n dst.tape u₂ (NR15.Root.Slice.sort N₂ H₂ b₀) k)

variable (glob : NR53.Recovery.Mid.Fir.Fast.Global (orderTag n low.tape) π₀ Δ)

variable {t₂ : ℕ}

def guarded (n : ℕ) (κ : Replace.Packet F) (i : Fin n) :=
  (range κ.1).filter (fun k => i ∈ Old.area n κ k)

def LedgerAt (κ : Replace.Packet F) (B : Base V n) (t : ℕ) : Prop :=
  ∀ g, (guarded n κ (B.axis g)).card ≤ t

def gates (κ : Replace.Packet F) (B : Base V n) (x₁ : Agenda.Files) (base : V → ℕ)
    (Γ : V → Upper (Fin n)) : Finset ℕ :=
  univ.biUnion fun g => insert (displace x₁ (κ.1+ (base g+(skeleton Γ g).nodes)))
    ((guarded n κ (B.axis g)).image (displace x₁))
local notation "walls" => (gates src.tape B x₁ base Γ)

omit w in
theorem charge_gate (q : LedgerAt src.tape B t₂) :
    (walls).card ≤ Fintype.card V * (t₂+1) := by
  refine card_biUnion_le.trans (le_trans (b:=∑ _ : V, (t₂+1)) ?_ ?_)
  · exact sum_le_sum fun i _ =>
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (q i)) _)
  simp

theorem strict_in (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (s : d₁ o ∉ walls) : o < rt := by
  refine (mem_packet.mp q).2.lt_of_ne ?_
  rintro rfl
  exact s (mem_biUnion.mpr ⟨g,mem_univ _,mem_insert_self _ _⟩)

include u₀ in
theorem active_in (h : o < src.count)
    (z : cut (displace x₁ o) ≠ none) : displace x₁ o ∈ walls := by
  have a := w.bound₀ h
  obtain ⟨i,u,t⟩ := u₀ _ a z
  have z := w.source i u
  change i ∈ Old.area n dst.tape _ at t
  rw [← w.top_area h] at t
  obtain ⟨g,b⟩ := w.maps.sync.all _ z
  exact mem_biUnion.mpr ⟨g,mem_univ _,mem_insert_of_mem
    (mem_image.mpr ⟨o,mem_filter.mpr ⟨mem_range.mpr h,w.region h t b (B.mem g)⟩,rfl⟩)⟩

end Colors
end NR53.Wedge.Spin.Deferred.Nested
