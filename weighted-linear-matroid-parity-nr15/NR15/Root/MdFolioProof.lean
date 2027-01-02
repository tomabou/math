import NR15.Root.MdFolioClaim
import NR15.Roll.Matched
import NR15.Root.MdSplitStock
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
import NR15.Flag.Calm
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


theorem Stowed.checked (v : Stowed g N H a b M) :
    Pack.Checked n g.chart := by
  intro i h
  exact Pack.checked_upper v.ok.tape (Nat.zero_le _) (by rw [zero_add,←v.ok.length];exact h)

theorem Stowed.steps (v : Stowed g N H a b M) :
    NR53.Repair.Actual.Retie.dual (mat g.op) = NR15.Filtered.chain (NR15.Reel.step n g.chart) (fun _ => True)
      g.chart.1 := by
  rw [NR15.Flag.Glass.basis_eq v.ok.tape.taped v.ok.length]
  exact Court.image _

theorem Stowed.increase (v : Stowed g N H a b M) (up : M ≤ M₀) (lim : M₀ ≤ H) :
    Stowed g N H a b M₀ := by
  have l := v.permit
  have e := Nat.mul_le_mul up up
  exact {v with permit := { l with active := l.active.trans_le up, narrow := lim, depth := l.depth.increase e, gap := l.gap.trans e }}

theorem listed (P : Parent F I n k rel₀) : CutList P.stream := by
  refine ⟨P.order,fun i => List.mem_toFinset.mp ?_⟩
  rw [P.all]
  exact mem_univ _

theorem Cold.cover (v : Cold P₀ base stub N H a b M₀ f active flags) :
    ∀ k < f.chart.1, ∃ i, Old.area n f.chart k ⊆ P₀.base.area i := by
  intro k l
  obtain ⟨i,q,r⟩ := v.sites.seen k l
  exact ⟨i,fun j u => v.sites.inside i k q r j u⟩

theorem Cold.all (v : Cold P₀ base stub N H a b M₀ f active flags) :
    ∀ k < f.chart.1, Old.area n f.chart k ⊆ (⋃ i, P₀.base.area i) := by
  intro k l
  obtain ⟨i,q⟩ := v.cover k l
  exact q.trans (Set.subset_iUnion _ i)

structure Dormant (P : Parent F I n k rel₀) (base : I → ℕ) (stub : TagBase F)
    (N H a b M : ℕ) (f : Part F n) (active : Mem Bool) (flags : Mem ℕ) : Prop
    extends Cold P base stub N H a b M f active flags where
  frozen : Frozen P.base P.ops (Spin.physical f.medium) (mat f.op)
  band : Carve.band P.base.area (Spin.physical f.medium) = Spin.physical f.medium
  sorted : LightOrder n f.chart f.lit N H a

theorem Claim.rules (q : Claim P₀ D base g f mask Δ)
    (v : Cold P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (χ₀) log j₀ D)
    (h : Stowed g N H a b M) :
    let x := dossier n g.z f.z log stub mask
    InputRules x.notice x.orders x.lit x.cold emb P₀.base P₀.base.axis
      (skeleton P₀.pieces) base x.upper x.tape Δ g.shape D g.owner g.fees g.medium
      j₀ g.bits P₀.fees := h.rules v.ready st v.sites v.tone v.price q.taskMask

end NR15.Root.Cargo
