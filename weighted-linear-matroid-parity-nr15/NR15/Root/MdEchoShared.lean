import NR15.Root.MdEchoCopy
import NR15.Tier.AuStorm
import NR15.Root.MdFolioRecord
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


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
    {side₀ : EntryData F} {grid : Grid F} {ν₀ : Fin n → Prop}


set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000


open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {Q₁ : FamilyOut F (Fin n)} {κ : Replace.Packet F}
  {U₀ : Matrix (Fin n) (Fin n) F}

theorem unify_echo
    (x : Upper.Kept (Resonant gate Λ (orderTag n κ).Known) true 0 c ρ π τ (signs s) Q₁ A₀)
    (y : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ (signs s) Q A₀)
    (st : Match.Straight n s κ) (fit : FitsInside c.full A₀ U₀) (count : κ.1 = c.nodes) :
    Upper.Kept (Resonant gate Λ (orderTag n κ).Known) true 0 c ρ π τ (signs s) Q A₀ := by
  let chk := Resonant gate Λ (orderTag n κ).Known
  have m₀ : Oversee κ π U₀ s chk (Stamped κ π U₀ chk) :=
    ⟨st,fun _ _ _ _ _ _ _ _ _ a => a.1,fun _ _ _ _ _ _ _ _ _ a b => ⟨a,b⟩⟩
  have z₀ := m₀.upper x (by intro i h;omega) (fun _ _ => rfl) fit
  have m₁ : Oversee κ π U₀ s (orderTag n κ).Known chk := by
    refine ⟨st,fun _ _ _ _ _ _ _ _ _ a => a,?_⟩
    intro k L π₁ t b l j v B h z
    refine ⟨h,fun a => ?_⟩
    have h' : k < κ.1 := h.valid
    obtain ⟨L',_,_,_,_,_,_,_,e,w⟩ := at_upper z₀ (Nat.zero_le k) (by omega)
    have eqL : L' = L := w.set.trans z.set.symm
    subst L'
    apply NR15.Flag.RT.echo_copy (e.2 a) w.spin z.spin w.confined z.confined
    · exact fun i u => (w.base i u).trans (z.base i u).symm
    · exact fun i u => (w.tips i u).trans (z.tips i u).symm
    · exact fun i u => (w.cols i u).trans (z.cols i u).symm
    exact fun i u j v => (w.form i u j v).trans (z.form i u j v).symm
  exact m₁.upper y (by intro i h;omega) (fun _ _ => rfl) fit

end NR15.Root.Cargo
