import NR15.Root.MdFolioClaim
import NR15.Root.MdPhaseTicket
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


theorem selected_hidden (st : P₀.now g.shape g.owner g.fees (χ₀) log j₀ D)
    (e : Every (offers P₀.base D P₀.pieces P₀.ops P₀.offers) S₁ Δ y) :
    (↑Δ : Set (Fin n)) ⊆ g.shape.hidden := by
  induction e with
  | empty => simp
  | @more S i J' J'' x y z take it central rest ih =>
    intro j u
    rcases mem_union.mp u with h|h
    · obtain ⟨X,b⟩ := it.2
      have d := b.inside j ((b.labels j).mpr ⟨j,h,rfl⟩)
      rw [P₀.data.zone] at d
      exact (st.2.1.hidden j).mpr ⟨i,d⟩
    exact ih h

theorem Claim.hidden (z : Claim P₀ D base g f mask Δ)
    (st : P₀.now g.shape g.owner g.fees (χ₀) log j₀ D) :
    (↑Δ : Set (Fin n)) ⊆ g.shape.hidden := by
  obtain ⟨_,m,_⟩ := z.hit
  exact selected_hidden st m

variable {q₀ : ℕ}
abbrev Part.order (f : Part F n) (N H a M q : ℕ) (mask : Mem Bool) (Δ : Finset (Fin n)) :=
  Tidy.Order n N H a M q f.chart f.cuts f.index f.lit (fun i => i ∈ Δ) mask

theorem Claim.liftable (z : Claim P₀ D base g f mask Δ)
    (v : Cold P₀ base stub N H a b M₀ f active flags)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    f.order N H a M₀ q₀ mask Δ :=
  Tidy.arrange (Stowed.ready v.ready).maid z.taskMask (Colors.cold_bill z.paid) q

def loadedRows (n N H a : ℕ) (f : Scroller F) (mask : Mem Bool) :=
  Tidy.sweep n N H a f.1.old f.2.1 f.2.2 f.1.board.2.1 mask true f.1.board.2.2

theorem Claim.lifted (z : Claim P₀ D base g f mask Δ)
    (v : Cold P₀ base stub N H a b M₀ f active flags)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    Match.Lined (Bands.colors n f.lit)
      (Tidy.backed f.chart f.lit N H a (fun i => i ∈ Δ) (Spin.physical f.medium))
        (loadedRows n N H a f.actual mask) :=
  (z.liftable v q).lifted v.ready.lined

end NR15.Root.Cargo
