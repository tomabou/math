import NR15.Root.MdStrands
import NR15.Root.MdEarlier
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

variable {D₂ : Postorder.Split.Table} {p₀ : Mem ℕ} 
  (raw₀ : NR15.Root.Slice.Raw n s' dst.tape D₂ p₀)
  (match₀ : ∀ o ∈ openSlots n src c,
      NR15.Root.Migrate.Aligned n src dst o (displace x₁ o))
  (match₁ : ∀ g, ∀ o ∈ quietSlots n low g Γ base (↑Δ),
      NR15.Root.Migrate.Aligned n low dst o (displace x₁ (src.count+o)))
local notation "d₀" => (displace x₁)
local notation "d₁" => (fun o => displace x₁ (src.count + o))
local notation "a₀" => (Reel.step n src.tape)
local notation "a₁'" => (Reel.step n low.tape)
local notation "a₂'" => (Reel.step n dst.tape)


include depth bits
include raw₀ match₀ match₁ in
theorem unmarked_chain :
    Filtered.chain (a₂') (new₁) dst.count =
      Filtered.chain (a₀) (old₁) src.count * Filtered.chain (a₁') (old₂) low.count := by
  refine interleave (w.strand₀ depth bits match₀) (w.strand₁ depth bits raw₀ match₁)
    (fun _ h _ q => w.displace_sep h q) ?_ ?_
  · intro k y
    rcases w.located y with ⟨i,h,rfl,_⟩|⟨g,i,h,rfl,_⟩
    · exact .inl ⟨i,h,rfl⟩
    exact .inr ⟨i,w.maps.leg h,rfl⟩
  intro i b q j y _
  obtain ⟨g,h⟩ := w.packet_of_small y
  apply raw₀.commute (w.bound₀ b) (w.bound₁ y)
  change Disjoint (Old.area n dst.tape (displace x₁ i))
    (Old.area n dst.tape (displace x₁ (src.tape.1+j)))
  rw [← w.top_area b,← w.belowArea h]
  exact Disjoint.mono_right (w.enclosed h) (w.open_of_small depth b q).2

theorem early (sc : NR15.Root.Migrate.Complete n src)
    (lc : NR15.Root.Migrate.Complete n low)
    (dc : NR15.Root.Migrate.Complete n dst)
    (s : Canopy.Sorted n src.tape) (l : Canopy.Sorted n low.tape)
    (b : t < dst.count) (y : new₁ t) :
    Pine.Earlier n dst.tape (Old.area n dst.tape t) dst.count := by
  rcases w.located b with ⟨i,h,rfl,_⟩|⟨g,i,h,rfl,_⟩
  · exact (w.above_link sc.nests).earlier sc dc (fun _ v => w.top_area v.1)
      s (w.open_of_new depth bits h y)
  exact (w.below_link g lc.nests).earlier lc dc
    (fun _ v => w.belowArea (mem_packet.mpr ⟨v.1,v.2.1.le⟩)) l
    (w.bottom_quiet depth bits h ((w.below_iff bits h).mpr y))

end Colors
end NR53.Wedge.Spin.Deferred.Nested
