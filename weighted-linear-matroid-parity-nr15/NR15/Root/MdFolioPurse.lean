import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo.Reopen
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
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
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {x : Reopen F}


/-- Costs for the two input tables and the return probes. -/
structure Prologue (x : Reopen F) (δ t : ℝ) : Prop where
  budget : 1 ≤ t
  width : (x.wide:ℝ) ≤ t
  upper : Filed x.live x.total x.high x.low x.cutoff x.side
  lower : Filed x.held x.total x.high x.low x.cutoff x.side
  books : Pivot.budget δ x.total x.high x.side ≤ t
  indexed : ∃ _ : NeZero x.wide,
    Rank.Together x.wide x.total x.high (x.cutoff+1) x.side x.file x.top x.bottom
  dues : Rank.archivePrice δ x.total x.high x.side ≤ t

theorem fixed_hour :
    Fixed F (fun p : Reopen F × ℕ =>
      ((if p.1.live.1.owner p.2 = p.2 then p.1.live.1.fee p.2 else -p.1.live.1.fee p.2) -
        p.1.patch.form p.2).toNat) := by
  have i : Fixed F (fun p : Reopen F × ℕ => p.2) := .right
  have m : Fixed F (fun p : Reopen F × ℕ => p.1.live.1.owner p.2) := by circuit
  have v : Fixed F (fun p : Reopen F × ℕ => p.1.live.1.fee p.2) := by circuit
  have b : Fixed F (fun p : Reopen F × ℕ => p.1.patch.form p.2) := by
    unfold TagBase.form
    circuit
  exact ((((m.eq i).branch v ((Fixed.int 0).minus v)).minus b).clip).congr
    (by intro p;simp)

theorem Prologue.ready (h : Prologue x δ t) (d : 0 < δ) :
    Dues x.file (9/4+δ) x.side x.high (Rank.archivePrice δ x.total x.high x.side)
      (logFactor (128*x.total)) ∧
    Depths x.file x.top x.bottom x.side x.high (logFactor (128*x.total)) := by
  obtain ⟨hn,r⟩ := h.indexed
  exact ⟨r.dues d,r.short⟩

variable (a : ι → Reopen F) (d : 0 < δ) (u : ∀ i, Prologue (a i) δ (T i))
include u

theorem paid_file : Paid F a (fun i => (a i).file) T := by
  have b : Budget T := fun i => (u i).budget
  have e : Fixed F (fun x : Reopen F => x.wide) := by circuit
  have f := e.payTab (.num 0) fixed_hour a b (fun i => (u i).width)
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have q : Fixed F (fun x : Reopen F × Mem ℕ =>
      (((x.1.live.1.old,x.1.held.1.old),Binder.desk x.1.book x.1.live.1.owner x.1.live.1.board),
        (x.1.live.1.board.2.1,x.1.held.1.board.2.1),(x.1.live.1.fee,x.1.held.1.fee),
        (x.1.chosen,x.1.live.1.cut),x.2)) := by
    unfold Binder.desk
    circuit
  exact (p.pair f).thenFixed q b

theorem paid_books : Paid F a (fun i => ((a i).top,(a i).bottom)) T := by
  have b : Budget T := fun i => (u i).budget
  have h : Fixed F (Pivot.copy (F:=F)) := by circuit
  have p := (Paid.input (F:=F) (a:=a) (T:=T)).snd.fst
  have g := (p.fst.thenFixed h b).seq (Needles.paid_stock _ (fun i =>
    ((u i).upper.cost δ).trans (u i).books))
  have f := (p.snd.thenFixed h b).seq (Needles.paid_stock _ (fun i =>
    ((u i).lower.cost δ).trans (u i).books))
  exact g.pair f

include d

theorem paid_brief : Paid F a (fun i => Rank.brief (a i).file) T :=
  (paid_file a u).seq ((Rank.paid_brief _ (fun i => ((u i).ready d).1)).mono
    (fun i => (u i).dues))

theorem paid_trials : Paid F a (fun i => (a i).trials) T := by
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have r := p.fst.snd.snd
  have l := (paid_file a u).pair (paid_books a u)
  exact (l.pair (r.snd.snd.snd.pair r.fst)).seq
    ((Rank.paid_probes _ _ _ (fun i => ((u i).ready d).1)
      (square_product F δ d) (by linarith) (fun i => ((u i).ready d).2)).mono
      (fun i => (u i).dues))

end NR15.Root.Cargo.Reopen
