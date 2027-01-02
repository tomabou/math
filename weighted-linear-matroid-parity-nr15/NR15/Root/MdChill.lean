import NR15.Root.MdInheritance
import NR15.Root.MdClipping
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
  (v : Pivot.Tray n N₀ H₀ a₁' b M₀ d θ π s₀ z.tape D₀ p₀ z.bits)

include e

theorem Ready.agrees (m : Mem Bool) : z.trim m = clip n z.tape m := by
  rw [← e.width]
  rfl

include u

theorem Ready.retains : Labels.Coherent n z.tape π (z.rest r) ∅ π := by
  apply Labels.Coherent.closed
  intro k h t l b i p q
  obtain ⟨g,v,w,s⟩ := (e.dark_iff h).mp t
  have f : (orderTag n z.tape).Fresh 0 d.zone := fun _ h => False.elim ((Nat.not_lt_zero _) h)
  exact (e.dark_iff (b.trans h)).mpr ⟨g,v,b.le.trans w,(u.memberAt e.odd f v (b.le.trans w) i p).mpr
    ((u.memberAt e.odd f v w i q).mp s)⟩

theorem Ready.off (k : ℕ) (h : k < z.tape.1) (t : z.rest r k = true) :
    Old.area n z.tape k ⊆ c.hidden := by
  obtain ⟨g,v,w,s⟩ := (e.dark_iff h).mp t
  have f : (orderTag n z.tape).Fresh 0 d.zone := fun _ h => False.elim ((Nat.not_lt_zero _) h)
  exact fun i q => u.layout.filling.subset v ((u.memberAt e.odd f v w i q).mp s)

theorem Ready.warms (f : Freeze (tree d I) (wait d I) tickets π π₁ ρ) :
    Labels.Coherent n z.tape π (z.kept r) c.hidden π₁ := by
  apply Labels.Coherent.exclude
  · intro k h t
    apply e.off u k h
    exact of_not_not fun b => t (by simp [kept,rest] at b ⊢; exact b)
  exact fun i t => (f.cold i (fun g p => t (u.layout.filling.subset (mem_univ g) p))).symm

theorem Ready.all_hidden (k : ℕ) (h : k < (z.coldTape r).1) :
    Old.area n (z.coldTape r) k ⊆ c.hidden := by
  obtain ⟨l,m,_⟩ := listed (z.rest r) (l:=z.tape.1) h
  rw [show z.coldTape r = _ from e.agrees (z.rest r), Tidy.zone (κ:=z.tape) h]
  exact e.off u _ l m


end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
