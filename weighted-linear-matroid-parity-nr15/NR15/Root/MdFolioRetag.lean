import NR15.Root.MdFolioNext
import NR15.Root.MdRevert
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


variable {B' : Base I n}

theorem reverse_same (h : Nested.Cycle.Same B B') : Nested.Cycle.Same B' B :=
  ⟨h.area.symm,h.axis.symm,
    fun g i w => (h.price g i (by rwa [h.area])).symm,
    fun g i w => (h.side g i (by rwa [h.area])).symm⟩

theorem Config.reinstate (v : Config task A w L P₀ D J S log j₀ g)
    (hi : Nested.Cycle.Bound e P₀ P₁) (fixed : Nested.Cycle.FixedOn P₀.base e) :
    Config task A w L P₁ D J S log j₀ g ∧ P₁.due D = P₀.due D := by
  have a := reverse_same (hi.same fixed)
  have q := v.stock
  have r : P₁.now g.shape g.owner g.fees (signs g.bits) log j₀ D :=
    ⟨a.path q.1,a.sync q.1 q.2.1,a.bound q.2.2⟩
  refine ⟨⟨v.legs,r,?_⟩,hi.equal_due fixed r⟩
  rw [hi.equal_op fixed,hi.equal_charge fixed r]
  exact v.history

theorem Above.fixed (a₁ : Above P₀ R₁ D₂ book₀ m₂)
    (f : Nested.Cycle.FixedOn P₀.base e) : Nested.Cycle.FixedOn R₁.base e :=
  fun i j b => fixed_origin f j ((a₁.before.2.1.hidden j).mpr ⟨i,b⟩)

theorem display_tags (f : Nested.Cycle.FixedOn P₀.base e) (v : rel₁ = Nested.Cycle.pairs e rel₀) :
    (∀ i, (P₀.pieces i).full.Pairs rel₁) ∧
    History rel₁ k P₀.origin P₀.axis P₀.fees P₀.base.side P₀.hold P₀.floor P₀.bill := by
  rw [v]
  refine ⟨fun g => pairs_inside (P₀.pairs g) ?_,retag P₀.past ?_⟩
  · intro i t j q r
    rw [Nested.Cycle.pairs,f g i ((P₀.data.zone g) ▸ t),f g j ((P₀.data.zone g) ▸ q)]
    exact r
  intro i t j q r
  rw [Nested.Cycle.pairs,fixed_origin f i t,fixed_origin f j q]
  exact r

theorem Config.corrected (v : Config task A w L P₀ D J S log j₀ g)
    (f : Nested.Cycle.FixedOn P₀.base e) (u : mates (Branched.layout task) = Nested.Cycle.pairs e rel₀) :
    ∃ P₁ : Parent F I n k (mates (Branched.layout task)),
      Nested.Cycle.Bound e P₀ P₁ ∧ Config task A w L P₁ D J S log j₀ g ∧
      P₁.due D = P₀.due D := by
  have q : ∃ P₁ : Parent F I n k (mates (Branched.layout task)),
      Nested.Cycle.Bound e P₀ P₁ := by
    rw [u]
    exact Nested.Cycle.parent _ _
  obtain ⟨p,b⟩ := q
  exact ⟨p,b,v.reinstate b f⟩

end NR15.Root.Cargo
