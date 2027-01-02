import NR15.Root.MdCabin
import NR15.Root.MdRoad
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




open NR15.Root.Mid
variable {start : V → ℕ} {r₁ : Fin n → Fin n}
local notation "ops" => (fun g => Ticket.operator (cards g))
local notation "cores" => (fun g => Ticket.core (cards g))

variable {board : Flip.Board F} {old : Shelf F}
variable {η : Fin n → ℤ} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {k : ℕ} {δ : ℤ}
variable {R₀ p h : ℕ} {J : Selection p} {S : Selection R₀} {a : Layout p S n}
  {A : Mat F R₀ p} {w : Fin p → ℤ} {L : Prices R₀ h}

variable {start : V → ℕ}
open Spin.Fold NR15.Root.Weave NR53.Branched.Reduce NR53.Branched.Reduce.Peel

namespace Cut
namespace Lens
variable {z : Lens F} {I : Finset ℕ} {r : Size} {tickets : vertices I → Ticket F n}
variable {t : ℕ} {order : List (vertices I)}

local notation "s₀" => (tone z n)


open NR53.Repair.Actual NR15.Root NR15.Root.Labels NR15.Root.Tidy
variable [NeZero n] {N₀ H₀ a₁' b M₀ : ℕ} {D₀ : Postorder.Split.Table} {p₀ : Mem ℕ}
  {r₁' : Fin n → Fin n}

variable (e : Ready z r c d I θ π τ Q A₀)
  (u : loaded z r c d I θ π τ Q A₀ tickets)
  (v : Tilt.Pack n N₀ H₀ a₁' b M₀ d θ π (z.tone n) z.tape D₀ p₀ z.bits)

open NR53.Branched.Refill NR15.Root.Carve NR15.Root.Slice NR15.Root.Pivot
open NR53.Phys NR53.Postorder.Split NR53.Postorder.Split.Pages.Compressed
variable {a' m : ℕ}

variable {a' m : ℕ} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
  {a₃ : Upper (Fin n)} {P' : FamilyOut F (Fin n)}
  {E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K₀ C₀ : Matrix (Fin n) (Fin n) F} {V₀ : Grid F}
local notation "desc" => tree d I
local notation "darkSlots" => coldTape z r

open NR15.Root.Tilt
open NR53.Repair NR53.Repair.Actual.Forest NR15.Filtered
include e


include v u
local notation "dense" => Spin.physical (forestForm M A₀)
local notation "α₀" => activeTape z r
local notation "β₀" => coldTape z r
local notation "ρ₀" => cover z r
local notation "κ₀" => tape z
local notation "β₁" => Tidy.clip n (tape z) (rest z r)
local notation "α₁" => Tidy.clip n (tape z) (kept z r)

theorem Ready.scatter
    (s : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (len : (darkSlots).1 = a₁.nodes)
    (w : Shell.Permit n N₀ H₀ a₁' (b+1) M₀ (darkSlots) D₁ p₁ z.bits)
    (t : Upper.Kept (orderTag n (z.activeTape r)).Known true 0 c ρ π₁ τ (signs s₀) Q' A₁)
    (deep : Deep (big (Slice.sort N₀ H₀ a₁') s₀) c)
    (d₁ : Carve.between u.ledger.area (dense) = transport
      (NR15.Filtered.chain (NR15.Reel.step n (darkSlots)) (fun _ => True) (Prod.fst (darkSlots)))
      (Spin.physical (forestForm M A₁)))
    (d₂ : Carve.band u.ledger.area (dense) =
      Spin.physical (forestForm (nilForm F n) E'))
    (y : NR15.Root.Match.Lined s₀ (lowTable z.tape z.bits N₀ H₀ a₁' (dense)) V₀) :
    NR15.Root.Match.Lined s₀ (lowTable (darkSlots) z.bits N₀ H₀ a₁'
      (Spin.physical (forestForm (nilForm F n) E'))) (strips n z.depth z.bits (ρ₀) V₀) ∧
    NR15.Root.Match.Lined s₀ (lowTable (α₀) z.bits N₀ H₀ a₁' (Spin.physical (forestForm M A₁)))
      (Road.go n N₀ H₀ a₁' (b+1) M₀ (darkSlots) D₁ p₁ z.bits
         (residue n z.depth z.bits (ρ₀) V₀)) := by
  have r₀ : Slice.Raw n s₀ (β₀) D₁ p₁ := w.raw
  have g : FixedOn u.ledger.area (passing n (β₀) z.bits N₀ H₀ a₁')⁻¹ :=
    (addressed s len (B₀:=u.ledger) (fun _ => rfl) r₀ _).2
  have f := e.all_hidden u
  have p (k) (_ : k < z.tape.1) : z.rest r k = true ↔ z.kept r k ≠ true := by
    simp [rest,kept]
  have sa : Ripe c := u.layout.ripe e.ripe
  have h (k) (o : k < (α₀).1)
      (j : ¬Slice.heavy n (α₀) z.bits (Slice.sort N₀ H₀ a₁') k) :
      Old.area n (α₀) k ⊆ c.hiddenᶜ :=
    Pivot.away t deep (upward _ _) sa (Nat.zero_le k) (by rw [zero_add,← e.length];exact o) j
  have dc (g) : u.ledger.area g ⊆ c.hidden := u.layout.filling.subset (mem_univ g)
  have cr : (β₀) = (β₁) := e.agrees _
  have ar : (α₀) = (α₁) := e.agrees _
  rw [cr] at f g r₀ d₁
  rw [ar] at h
  have io := Carve.first v.bound.toRaw r₀ f g p h dc d₁
  have ii := Carve.inner_low v.bound.toRaw f g p h dc (dense)
  rw [← cr,← ar] at io
  rw [← cr,d₂] at ii
  obtain ⟨qo,qi⟩ := e.split_rows y
  refine ⟨?_,Road.direct w ?_⟩
  · rw [← ii];exact qo
  rw [← io];exact qi

theorem Ready.parcel
    (st : Silent (orderTag n (darkSlots)) θ π (signs s₀) (desc) (z.coldStart r d I)
      (wait d I) tickets 0 a₁ univ P' E')
    (p : Partners a₁.zone) (fr : Freeze (desc) (wait d I) tickets π π₁ ρ)
    (len : (darkSlots).1 = a₁.nodes) :
    let q := Tidy.shelf n z.tape D₀ p₀ (z.rest r)
    Slice.Raw n s₀ (darkSlots) q.thin q.positions := by
  have a := e.sleep v st p
  exact (Needles.prepared (st.kept fr e.odd) a.strong.ripe len a.sound).toRaw


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
