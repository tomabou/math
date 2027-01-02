import NR15.Flag.VirtualConfig
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Root.Cargo.Insert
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

variable {g f : Part F n}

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


open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
variable {side₀ : EntryData F} {R : ℕ}


theorem flexible (q : g.Ready N H a b M) :
    Tilt.Flex n N H a b M g.shape g.owner g.bits g.chart g.cuts g.index g.lit :=
  ⟨q.tray.strong,q.tray.pair,q.tray.cpt,q.tray.pad,q.tray.bound.sound,
   q.tray.room,q.tray.leaves,q.tray.tally,q.tray.count,q.tray.rows,q.tray.run⟩

theorem supported (q : g.Ready N H a b M) :
    Splice.Sound n (g.chart,trial g) ∧
    (trial g).1.1 ≤ 36*Fintype.card {i // g.bits i = true}+2 := by
  have v := flexible q
  have e := v.travel q.ok q.tray.rated
  refine ⟨e.bound.sound,?_⟩
  obtain ⟨p,t₁⟩ := v.status q.ok
  have y := p.eligible.records (j:=2*(Pivot.idle g.z).height) le_rfl
  have h₀ := v.ready_count q.ok
  have f : Pivot.report (Pivot.primer g.z g.cuts g.index) =
      shortOutput (Pivot.idle g.z).operand := congrArg shortOutput t₁
  unfold trial
  rw [f]
  change (Pivot.idle g.z).notes.1 ≤ _
  omega

variable (x : Scheme I g.z g.shape g.owner t)
local notation "dest" => patched g t x

include x

theorem left (q : g.Ready N H a b M) :
    (roster g.z).1 ≤ Fintype.card {i // g.bits i = true} :=
  counted x.names q.ok

theorem slots_count (q : g.Ready N H a b M) (h : 10*n ≤ N) :
    (dest).chart.1 ≤ N := by
  have c := x.pass.ceiling
  have d := left x q
  have m : Fintype.card {i // g.bits i = true} ≤ n := by
    simpa using Fintype.card_subtype_le (fun i => g.bits i = true)
  have y : g.z.old.1 ≤ 2*(2*n+1) := Cargo.long q
  change amount g.z (routes g.z t) ≤ N
  have := NeZero.pos n
  omega

theorem offset_bounds (q : g.Ready N H a b M) :
    Splice.Sound n ((dest).chart,(dest).cuts,(dest).index) ∧
    (dest).cuts.1 + 1 ≤ H*H - Fintype.card {i // g.bits i = true} := by
  obtain ⟨h₀,h₁⟩ := supported q
  obtain ⟨p₀,p₁⟩ := x.pass.connected (D:=(trial g).1) (p₀:=(trial g).2)
    q.ok.width x.names.directory.inj h₀
  refine ⟨p₀,?_⟩
  change (slices g.z t (trial g).1).1+1 ≤ _
  have := left x q
  have := q.tray.rows
  omega

theorem bounded (q : g.Ready N H a b M) :
    Needles.Bound n g.bits (dest).chart (dest).cuts (dest).index :=
  Needles.prepared (compatible x q).tape (x.all q.tray.strong).ripe
    (compatible x q).length (offset_bounds x q).1

end NR15.Root.Cargo.Insert
