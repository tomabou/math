import NR15.Root.MdShipment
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

structure Stowed (g : Part F n) (N H a b M : ℕ) : Prop where
  ok : Shelf.Ok g.z g.shape g.root g.owner g.fees g.endFee g.bits g.offer g.op g.edge
  lined : Match.Lined (Bands.colors n g.lit)
    (lowTable g.chart g.lit N H a (Spin.physical g.medium)) g.grid
  permit : Shell.Permit n N H a (b+1) M g.chart g.cuts g.index g.lit
  bound : Needles.Bound n g.bits g.chart g.cuts g.index
  close : Nearby g.bits g.chart g.cuts
  tint : Bands.colors n g.lit = g.bits
  deep : Deep (big (Slice.sort N H a) (Bands.colors n g.lit)) g.shape
  strong : Weave.Strong g.shape
  pair : Refill.Partners g.shape.zone
  cpt : Bands.Compact n g.lit g.chart
  short : NR15.Coat.Short g.bits g.chart
  rows : 100*Fintype.card {i // g.bits i = true}+10 ≤ H*H
  hinge : 4*a+14 ≤ H

namespace Stowed
variable (st : Stowed g N H a b M)
include st

theorem data : Uses n g.chart g.piles ∧ Bounded g.piles n N := by
  have y : g.z.width = n := st.ok.width
  have z : g.piles = (decorate n g.chart g.cuts g.index).columns := by
    change (decorate g.z.width g.chart g.cuts g.index).columns = _
    rw [y]
  rw [z]
  refine ⟨st.bound.used st.cpt,fun i h => (st.bound.bounded i h).trans ?_⟩
  have u := st.permit.runs
  have r := st.permit.room
  have p := st.permit.space
  omega

theorem modest : Modest n H (Bands.colors n g.lit) := by
  rw [st.tint]
  exact ⟨st.rows⟩

theorem long : g.chart.1 ≤ 2*(2*n+1) :=
  concise g.chart g.bits g.shape ⟨_,_,_,_,_,st.ok.tape⟩ st.ok.length st.short

theorem fee : signs g.bits = palette n g.lit :=
  congrArg signs st.tint.symm

theorem maid : Tidy.Maid n N H a M g.chart g.cuts g.index g.lit := by
  have v := st.permit.toLayout
  refine ⟨{v with bottom:=le_rfl, depth:=v.depth.mono (fun k _ => v.both k)},
    ?_,st.hinge,?_⟩
  · rw [st.tint]
    exact st.close
  have b := st.deep
  rw [st.tint] at b ⊢
  exact ⟨_,_,_,_,_,_,st.ok.tape,st.ok.length,st.strong.ripe,b⟩

omit st in
theorem ready (v : Part.Ready g N H a b M) : Stowed g N H a b M :=
  ⟨v.ok,v.lined,v.tray.permit,v.tray.bound,v.tray.close,v.tray.tint,rendered v,
    v.tray.strong,v.tray.pair,v.tray.cpt,v.tray.short,v.tray.rows,v.tray.room.hinge⟩
end Stowed
end NR15.Root.Cargo
