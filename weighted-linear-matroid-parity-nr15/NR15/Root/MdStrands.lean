import NR15.Root.MdLightLow
import NR15.Root.MdReweave
import NR15.Root.MdSameStep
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


theorem bound₀ (b : o < src.count) : d₀ o < dst.count :=
  (w.top b).1.trans_eq w.front.symm

theorem bound₁ (b : o < low.count) : d₁ o < dst.count := by
  obtain ⟨_,q⟩ := w.packet_of_small b
  exact (w.base_at q).1.trans_eq w.front.symm

theorem displace_sep (b : o < src.count) (d : t < low.count) :
    d₀ o ≠ d₁ t := by
  have q : x₁.total = src.count + low.count := w.paint.size
  intro h
  have y := w.paint.single o (by omega) (src.count+t) (by omega) h
  omega

include depth bits

include match₀ in
theorem strand₀ :
    Strand (a₀) (a₂') (old₁) (new₁) (d₀) src.count dst.count := by
  refine ⟨fun _ => w.bound₀,?_,fun _ => w.above_iff depth bits,?_,?_⟩
  · intro i b j d y
    have q : x₁.total = src.count + low.count := w.paint.size
    exact w.paint.single i (by omega) j (by omega) y
  · intro i b p
    exact (match₀ _ (w.open_of_small depth b p)).step b (w.bound₀ b)
  intro i b _ j d _ ij r
  exact ((w.higher d b).mp r).not_ge ij.le |>.elim

include raw₀
include match₁ in
theorem strand₁ :
    Strand (a₁') (a₂') (old₂) (new₁) (d₁) low.count dst.count := by
  refine ⟨fun _ => w.bound₁,?_,?_,?_,?_⟩
  · intro i b j d y
    have q : x₁.total = src.count + low.count := w.paint.size
    exact Nat.add_left_cancel (w.paint.single (src.count+i) (by omega) (src.count+j) (by omega) y)
  · intro i b
    obtain ⟨_,q⟩ := w.packet_of_small b
    exact w.below_iff bits q
  · intro i b p
    obtain ⟨_,q⟩ := w.packet_of_small b
    exact (match₁ _ _ (w.bottom_quiet depth bits q p)).step b (w.bound₁ b)
  intro i b _ j d _ ij r
  obtain ⟨g,q⟩ := w.packet_of_small b
  obtain ⟨_,v⟩ := w.packet_of_small d
  apply raw₀.commute (w.bound₁ d) (w.bound₁ b)
  change Disjoint (Old.area n dst.tape (displace x₁ (src.tape.1+j)))
    (Old.area n dst.tape (displace x₁ (src.tape.1+i)))
  rw [← w.belowArea v,← w.belowArea q]
  by_contra h
  exact ((w.lower (w.leg_of_meet q d h) q).mp r).not_ge ij.le

end Colors
end NR53.Wedge.Spin.Deferred.Nested
