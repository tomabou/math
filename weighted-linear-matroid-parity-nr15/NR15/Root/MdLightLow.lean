import NR15.Root.MdLightMap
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

open NR15 NR15.Root.Slice NR15.Root.Tidy Cut
variable {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool}
local notation "th" => NR15.Root.Slice.sort N₂ H₂ b₀
local notation "old₁" => (fun k => ¬heavy n src.tape f (th) k)
local notation "old₂" => unmarked n low.tape (fun i => i ∈ Δ) j N₂ H₂ b₀
local notation "new₁" => unmarked n dst.tape (fun i => i ∈ Δ) u₂ N₂ H₂ b₀
variable (depth : Deep (Cut.big (NR15.Root.Slice.sort N₂ H₂ b₀) (Bands.colors n f)) c)
   (bits : Bands.colors n u₂ = s')


theorem packet_of_small (b : o < low.count) :
    ∃ g, o ∈ Agenda.packet (skeleton Γ) base g := by
  obtain ⟨g,y⟩ := w.maps.files.seen o b
  exact ⟨_,mem_packet.mpr (((w.maps.files.ends g).2 o b).mp y)⟩

theorem clear_bottom (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (p : ¬Reel.flagged low.tape (fun i => i ∈ Δ) o) :
    ∀ i ∈ arm n low o, Bands.colors n j i = s' i := by
  intro i z
  have l := w.hue_at q i z
  have a : i ∉ Δ := fun b => p ⟨i,z,b⟩
  simp only [onSide,a,mem_coe,ite_false,signs] at l
  split_ifs at l <;> simp_all

include bits
theorem below_iff (q : o ∈ Agenda.packet (skeleton Γ) base g) :
    old₂ o ↔ new₁ (displace x₁ (src.count+o)) := by
  unfold unmarked heavy Reel.flagged
  change (¬Cut.big (th) (Bands.colors n j) _ ∧ _) ↔
    (¬Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape (displace x₁ (src.tape.1+o))) ∧
      ¬∃ i ∈ Old.area n dst.tape (displace x₁ (src.tape.1+o)), i ∈ Δ)
  rw [bits,← w.belowArea q]
  exact and_congr_left (fun z => not_congr (NR15.Root.Pivot.big_same _ (w.clear_bottom q z)))

include depth
theorem bottom_quiet (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (p : old₂ o) :
    o ∈ quietSlots n low g Γ base (↑Δ) := by
  obtain ⟨a,b⟩ := mem_packet.mp q
  refine ⟨a,b.lt_of_ne ?_,Set.disjoint_left.mpr (fun i x y => p.2 ⟨i,x,y⟩)⟩
  intro h
  subst o
  apply ((w.below_iff bits q).mp p).1
  have m : Old.area n low.tape (base g+(skeleton Γ g).nodes) = B.area g :=
    Set.ext fun i => (w.maps.tail g i)
  change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
  rw [bits,← w.belowArea q,m]
  exact w.big depth g

end Colors
end NR53.Wedge.Spin.Deferred.Nested
