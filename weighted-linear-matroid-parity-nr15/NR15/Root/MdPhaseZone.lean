import NR15.Root.MdPhase
import NR15.Root.MdStrands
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

include zd in
theorem lift_data (q : o ∈ Agenda.packet (skeleton Γ) base g) (a : o < rt) :
    beginAt (γ₀) (d₁ o) = beginAt (β₁) o ∧
      lengthAt (γ₀) (d₁ o) = lengthAt (β₁) o := by
  obtain ⟨h,_,y,r⟩ := w.toInputRules.strict (mem_packet.mp q).1 a
  have z : Group n (n₀.raw.bit (d₁ o)) = {i | (β₀).zone o i} := by
    rw [← w.zones _ h]
    exact (w.belowArea q).symm
  rw [z] at r
  have e := (r _ (nodup_toList _) (picked_exact (β₀) Δ o)).1
  change ((dst.tape.2.1.2 (d₁ o)).2.2.1 = _ ∧ (dst.tape.2.1.2 (d₁ o)).2.2.2.1 = _)
  rw [zd]
  have g := Script.flags (s:=n₀.script) (n:=n) (x:=simulate n₀.script.1 n₀.choices c₀ c₁ x' y') h
  change (n₀.script.refreshed n _).2.1.2 _ = _ at g
  rw [g]
  exact ⟨e,y⟩

include depth bits in
theorem small_strict (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (s : ¬expensive (d₁ o)) : o < rt := by
  refine (mem_packet.mp q).2.lt_of_ne ?_
  rintro rfl
  apply s
  change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
  rw [bits,← w.belowArea q,show Old.area n low.tape (rt) = B.area g from
    Set.ext (fun i => w.maps.tail g i)]
  exact w.big depth g

include depth bits u₀ allow in
theorem active_free (h : o < src.count)
    (not_nil : cut (displace x₁ o) ≠ none) (p : ¬paid (displace x₁ o)) : False := by
  have a := w.bound₀ h
  obtain ⟨i,u,t⟩ := u₀ _ a not_nil
  have z := w.source i u
  change i ∈ Old.area n dst.tape _ at t
  rw [← w.top_area h] at t
  obtain ⟨g,b⟩ := w.maps.sync.all _ z
  apply allow _ a not_nil p
  change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
  rw [bits,← w.top_area h]
  exact upward _ _ (w.region h t b) (w.big depth g)

end Colors
end NR53.Wedge.Spin.Deferred.Nested
