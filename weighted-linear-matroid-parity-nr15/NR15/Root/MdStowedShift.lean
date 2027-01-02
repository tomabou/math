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

def rotated (g : Part F n) (e : Fin n ≃ Fin n) (z₁ : Shelf F) (y₁ : Grid F) (p₁ : Mem ℕ)
    (c : Upper (Fin n)) (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    Part F n :=
  ⟨z₁,y₁,g.cuts,p₁,c,turn e g.root,turn e g.owner,g.fees ∘ e,g.endFee ∘ e,g.bits ∘ e,Q,A₀,
    g.edge.pull (incl F e.toEmbedding)⟩

local notation "img" => rotated g e z₁ y₁ p₁ c Q A₀
variable (tr : NR15.Flag.Macro.Migrate.Trace n g.bits g.chart z₁.old e g.cuts g.index p₁)
    (v : Part.Ready g N H a b M)
include tr v

theorem shifted_rows :
    Fintype.card {i : Fin n // (g.bits ∘ e) i = true} =
      Fintype.card {i // g.bits i = true} :=
  Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem shifted_permit (col : Bands.colors n z₁.board.2.1 = g.bits ∘ e) :
    Shell.Permit n N H a (b+1) M z₁.old g.cuts p₁ z₁.board.2.1 := by
  have h := v.tray.room
  refine ⟨⟨?_,h.room,?_,tr.count.trans_le v.tray.count,h.big,h.active,h.small,h.width,?_⟩,
    ?_,h.span,h.scale⟩
  · change Raw n (Bands.colors n z₁.board.2.1) z₁.old g.cuts p₁
    rw [col]
    exact tr.bound.toRaw
  · rw [Pivot.rows,col,shifted_rows tr v]
    have := v.tray.run
    have := v.tray.rows
    omega
  · apply unmarked_relaxed
    rw [col]
    exact v.tray.tally.map tr.depth (shifted_rows tr v).le (Or.inl le_rfl)
  rw [col]
  exact tr.window v.tray.window

theorem shifted (fr : UpperFrame e.toEmbedding g.shape c)
    (ok : Shelf.Ok z₁ c (turn e g.root) (turn e g.owner) (g.fees ∘ e) (g.endFee ∘ e)
      (g.bits ∘ e) Q A₀ (g.edge.pull (incl F e.toEmbedding)))
    (grid : Match.Lined (g.bits ∘ e) (lowTable z₁.old z₁.board.2.1 N H a
      (Spin.physical (forestForm (g.edge.pull (incl F e.toEmbedding)) A₀))) y₁) :
    Stowed (img) N H a b M := by
  have col : Bands.colors n z₁.board.2.1 = g.bits ∘ e := funext ok.values.color
  have h := NR15.Flag.Macro.Migrate.strong fr v.tray.strong
  have adj := tr.adjacent v.tray.cpt v.tray.tint
  have shade := v.tray.leaves.deep v.ok.lasting v.ok.tape
  have all : Bands.Compact n z₁.board.2.1 z₁.old := by
    refine Weave.compact (r:=true) (ρ:=NR15.Flag.Macro.Migrate.turn e g.owner) (π:=g.fees ∘ e) (p:=g.endFee ∘ e) (Q:=Q) (A₀:=A₀) ?_ (h.full ok.tape ok.length) ?_ ok.length h.ripe ?_
    · rw [col];exact adj
    · rw [col];exact ok.tape
    rw [col];exact ok.leaves
  refine ⟨ok,?_,shifted_permit (g:=g) (e:=e) tr v col,tr.bound,tr.nearby v.tray.close,col,?_,h,sites fr v.tray.pair,
    all,tr.short v.tray.short,?_,v.tray.room.hinge⟩
  · rw [← col] at grid
    exact grid
  · change Deep _ c
    change Deep (big (Slice.sort N H a) (Bands.colors n z₁.board.2.1)) c
    rw [col]
    exact NR15.Flag.Macro.Migrate.deep fr shade
  change 100*Fintype.card {i : Fin n // (g.bits ∘ e) i = true}+10 ≤ H*H
  rw [shifted_rows tr v]
  exact v.tray.rows
end NR15.Root.Cargo
