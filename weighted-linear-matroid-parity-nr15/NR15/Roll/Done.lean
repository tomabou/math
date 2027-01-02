import NR15.Roll.Early
import NR15.Roll.Matched
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Shell
open NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {T : I → ℝ} {X : I → Entry F}
  {Q : I → ℕ} {Y : I → Grid F} {R : I → Mem ℕ} {A : I → Marks}
  {a h N M H j : I → ℕ} {δ : ℝ}


variable (d : 0 < δ) (x : I → Entry F)
variable (w : ∀ i, Ready (N i) (H i) (a i) (h i) (M i) (j i) (x i))
include d w
local notation "time₀" => fun i => Bill δ (N i) (H i) (M i) (j i)




def ticket (x : Entry F) (Y : Grid F) :=
  (Slice.onlyTicket x.length x.1.1 x.1.2.1 (x.depth+1) x.side x.book.tape x.track.1
    x.track.2 x.book.cold Y,x.1.2.2.1,x.series)

theorem paid_later : Paid F x (fun i => (x i).later) (time₀) := by
  have b : Budget (time₀) := fun i => ((w i).budget d).1
  have f : Fixed F (fun y : Entry F × Grid F => ticket y.1 y.2) := by
    unfold ticket Slice.onlyTicket
    circuit
  have p := (Paid.input.pair (paid_data d x w)).seq (f.paid _ b)
  let T := fun i => (Slice.onlyTicket (x i).length (N i) (H i) (h i+1) (M i)
    (x i).book.tape (x i).track.1 (x i).track.2 (x i).book.cold (x i).data,a i,(x i).series)
  have t : Paid F x T (time₀) := by
    refine p.congr ?_
    intro i
    unfold T ticket Entry.depth Entry.side
    rw [(w i).numbers]
  have o := (paid_transform d (fun i => (x i).data) (fun i => (w i).bulk)).mono
    (fun i => ((w i).budget d).2.1)
  refine (t.seq o).congr ?_
  intro i
  unfold Entry.later Entry.depth Entry.side
  rw [(w i).numbers]

theorem paid : Paid F x (fun i => close (x i)) (time₀) := by
  have b : Budget (time₀) := fun i => ((w i).budget d).1
  have c (i) := ((w i).estimates d).1
  have e := Paid.input (F:=F) (a:=x) (T:=time₀)
  have v : Fixed F (fun z : ((ℕ × ℕ) × Mem ℕ × Grid F × Grid F) =>
      Ledger.span z.1.2) := by unfold Ledger.span; circuit
  have p : Fixed F (fun z : (((ℕ × ℕ) × Mem ℕ × Grid F × Grid F) × ℕ) × ℕ =>
      if z.2 < z.1.1.1.2 then z.1.1.2.2.2 z.2 (z.1.1.2.1 z.1.2)
      else z.1.1.2.2.1 z.1.2 z.2) := by circuit
  have r := e.snd.snd.snd.snd.fst.fst.pair e.snd.fst.fst.fst.snd.snd.fst.fst
  exact (r.pair ((paid_pick d x w).pair ((paid_early d x w).pair (paid_later d x w)))).seq
    (Fixed.left.fst.payRect v p _ b (fun i => ⟨(c i).cols,(c i).side,(c i).space⟩))


end NR53.Wedge.Spin.Deferred.Nested.Returning
