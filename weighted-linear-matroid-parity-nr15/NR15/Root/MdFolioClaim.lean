import NR15.Root.MdFolioLow
import NR15.Root.MdFolioEcho
import NR15.Root.MdFolioPoint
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


abbrev entry (P : Parent F I n k rel₀) (base : I → ℕ) (f : Part F n) :=
  LoggedEcho P.base P.axis P.fees P.pieces P.ops P.offers (orderTag n f.chart) base f.medium

structure Cold (P : Parent F I n k rel₀) (base : I → ℕ) (stub : TagBase F)
    (N H a b M : ℕ) (f : Part F n) (active : Mem Bool) (flags : Mem ℕ) : Prop where
  ready : Part.Ready f N H a b M
  sites : Sectors P.base P.pieces base f.chart
  clock : stub.Encodes P.base
  tone : P.base.side = signs f.bits
  price : f.fees = P.fees
  owner : f.owner = P.axis
  heights : ∃ pin, Seeded n (f.supply N H a b M active flags) f.shape pin
      f.owner f.fees f.endFee f.bits f.offer f.op ∧
    ∀ i, NR53.Recovery.Mid.Fir.Fast.Anchored n (entry P base f i)
      (f.supply N H a b M active flags) pin (P.pieces i) (P.base.axis i)
        P.base.side (P.base.price i) (P.offers i) (P.ops i)

def decision (N H a b M : ℕ) (x z : Scroller F) (log : Binder F)
    (active : Mem Bool) (flags : Mem ℕ) :=
  ((NR53.Recovery.Mid.Fir.skin (Pivot.dots z N H a b M (Solo.ids z.1 active flags)),
    textBook z), Binder.desk log x.1.owner x.1.board)

abbrev maskAt (solver : NR53.Recovery.Book.Solver F) (N H a b M : ℕ)
    (g f : Part F n) (log : Binder F) (active : Mem Bool) (flags : Mem ℕ) :=
  Thaw.Fast.expose solver (decision N H a b M g.actual f.actual log active flags)

structure Claim (P : Parent F I n k rel₀) (D : I → Act F n) (base : I → ℕ)
    (g f : Part F n) (mask : Mem Bool) (Δ : Finset (Fin n)) : Prop where
  taskMask : ∀ i : Fin n, mask i.val = true ↔ i ∈ Δ
  hit : ∃ y, Every (offers P.base D P.pieces P.ops P.offers) Set.univ Δ y ∧
    vac (g.medium.C y) ≠ 0
  paid : NR53.Recovery.Mid.Fir.Fast.Global (orderTag n f.chart) f.fees Δ
  ready : ∀ i, entry P base f i Δ

local notation "offer₀" => decision N H a b M₀ g.actual f.actual log active flags
local notation "mask₀" => maskAt solver N H a b M₀ g f log active flags
local notation "u₀" => f.supply N H a b M₀ active flags

theorem Cold.decide (v : Cold P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (h : Stowed g N H a b M)
    (e : 0 < δ) (ok : NR53.Recovery.Book.Double.Solves δ solver C) :
    let Ω := chosen n (mask₀)
    Claim P₀ D base g f (mask₀) Ω ∧
      (ends (u₀)).1 ≤ 4*(shade n (u₀)).card + 2 ∧
      Thaw.Fast.Licensed δ solver C (offer₀)
        (Thaw.Fast.time δ n f.chart.1 (shade n (u₀)).card j₀ (Ledger.tally g.bits)
          (Fintype.card I) N (ends (u₀)).1 Ω.card) := by
  obtain ⟨pin,q,s⟩ := v.heights
  have b := data v.ready
  obtain ⟨⟨y,a₀,x⟩,G,E,l,u⟩ := Thaw.Fast.seedEcho q (h.closed st) P₀.data.zone
    s b.1 b.2 v.ready.tray.cpt e ok
  rw [h.keep st a₀] at x
  exact ⟨⟨fun _ => chosen_iff.symm,⟨y,a₀,x⟩,G,E⟩,l,u⟩

end NR15.Root.Cargo
