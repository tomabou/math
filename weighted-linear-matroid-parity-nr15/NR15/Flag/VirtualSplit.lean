import NR15.Flag.VirtualKit
import NR15.Flag.VirtualPurpose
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


variable {size : Cut.Size} {C : Finset ℕ} (x : Scheme I g.z g.shape g.owner (t+1))
local notation "dest" => patched g (t+1) x
variable {focus₀ : Lens F}
set_option maxHeartbeats 700000 in
theorem split (v : Frame task A w L P₃ D J S log side₀ j₀ d₀ N H a b M R g)
    (h : 10*n ≤ N)
    (hd : focus₀.gauge = (t,1))
    (ht : focus₀.tape = (dest).chart) (hb : focus₀.bits = (dest).lit)
    (y : Lens.Ready (focus₀) size c (dest).shape C (dest).owner (dest).fees (dest).endFee
      (dest).offer (dest).op) :
    Lens.SplitKit n N H a b M c (dest).shape C (dest).owner (dest).fees (dest).endFee
      (dest).offer (dest).op (focus₀) size (dest).cuts (dest).index := by
  have q := v.ready
  have a := tray x q h
  have b := compatible x q
  have col : Lens.tone (focus₀) n = g.bits := by
    unfold Lens.tone
    rw [hb]
    exact q.tray.tint
  have w := y.freeze
  have ev : Lens.gauge (focus₀) = ReserveSplit.gauge (t+1) := by
    rw [hd]
    unfold ReserveSplit.gauge
    exact Prod.ext rfl (by change 1 = min (t+1) 1; omega)
  rw [ev] at w
  have u := x.overlay q.ok q.tray.strong w
  have u' : Overlay n g.chart focus₀.tape g.fees (dest).fees (routes g.z (t+1)).2.1 C := by
    rw [ht]
    exact u
  refine ReserveSplit.Registry.kit (D₀:=g.cuts) (x:=(dest).z) (u₀:=g.root) (J:=g.edge)
    y u' ?_ ?_ ?_ q.tray.rated q.tray.bound.tape.pivot ?_ ?_ ?_
  · rw [col]
    exact b
  · rw [col,ht,hb]
    exact a
  · rw [hb]
    exact q.tray.cpt
  · rw [col]
    exact q.tray.short
  · rw [col]
    exact q.tray.tally
  rw [col]
  have i := left x q
  obtain ⟨s,d⟩ := supported q
  have f := (x.pass.connected (D:=(trial g).1) (p₀:=(trial g).2)
    q.ok.width x.names.directory.inj s).2
  change (slices g.z (t+1) (trial g).1).1 + 1 ≤ _
  omega

end NR15.Root.Cargo.Insert
