import NR15.Flag.VirtualLimit
import NR15.Flag.VirtualMargin
import NR15.Flag.VirtualLow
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

variable (x : Scheme I g.z g.shape g.owner t)
local notation "dest" => patched g t x


theorem black (q : g.Ready N H a b M) :
    ∀ k < (dest).chart.1, ∃ i : Fin n, ((dest).chart.2.1.2 k).2.2.2.2 i.val = true ∧
      (dest).lit i.val = true := by
  let y := x.pass
  let inj := x.names.directory.inj
  intro k h
  rcases y.complete inj h with ⟨j,a₀,rfl⟩|⟨j,a₀,rfl⟩
  · obtain ⟨i,mem,l⟩ := (q.tray.cpt.live a₀).2
    refine ⟨i,?_,l⟩
    change i ∈ Old.area n (tape (routes g.z t) g.z) ((routes g.z t).2.1 j)
    rw [y.top_entry a₀.le,y.old_area a₀]
    exact mem
  obtain ⟨i,p,b⟩ := lasting_dark q.ok.lasting (x.names.hit (x.relabel j))
    _ (x.names.inside _) (x.names.fixed _)
  refine ⟨i,?_,?_⟩
  · change ((tape (routes g.z t) g.z).2.1.2 ((routes g.z t).2.2 j.val)).2.2.2.2 i.val = true
    rw [y.branch]
    have eq := (y.added inj ((y.token j).mp a₀)).2
    have a := congrArg (fun z => z.1.2.2.2.2 i.val) eq
    exact a.trans ((y.valid.area_iff _ _).mpr p)
  change Bands.colors n g.z.board.2.1 i = true
  rw [q.tray.tint]
  exact b

theorem tray (q : g.Ready N H a b M) (h : 10*n ≤ N) :
    Tilt.Kit n N H a b M (dest).shape g.owner (dest).fees g.bits (dest).chart
      (dest).cuts (dest).index (dest).lit := by
  refine ⟨⟨x.all q.tray.strong,?_,black x q,
    x.pass.padded x.names.directory.inj q.tray.pad,bounded x q⟩,
    q.tray.room,q.tray.tint,?_,slots_count x q h,q.tray.rows,(offset_bounds x q).2⟩
  · have a₀ := q.tray.pair
    rw [← x.support] at a₀
    exact a₀
  intro l α b
  obtain ⟨_,s⟩ := x.sites b
  exact q.tray.leaves s

theorem prepared (q : g.Ready N H a b M) (h : 10*n ≤ N) :
    Part.Prepared (dest) N H a b M := by
  refine ⟨compatible x q,tray x q h,?_⟩
  have e := x.pass.same_low x.names.directory.inj
    (q.ok.width.trans q.tray.bound.sound.width.symm)
    g.lit N H a (Spin.physical g.medium)
  change Match.Lined (Bands.colors n g.lit)
    (lowTable (tape (routes g.z t) g.z) g.lit N H a (Spin.physical g.medium)) g.grid
  rw [e]
  exact q.lined

theorem before (v : Frame task A w L P₃ D J S log side₀ j₀ d₀ N H a b M R g)
    (h : 10*n ≤ N) :
    BeforePush task A w L P₃ D J S log side₀ j₀ d₀ N H a b M R (dest) :=
  ⟨config x v.config v.ready,prepared x v.ready h,access x v.given,v.check,
    x.pass.margin (x.names.moved x.sort) x.room (ReserveSplit.moved_margin x.sort v.margin)⟩

theorem far (x : Scheme I g.z g.shape g.owner (t+1)) :
    Spacious (t,1) (patched g (t+1) x).shape :=
  ReserveSplit.far t x.prior

end NR15.Root.Cargo.Insert
