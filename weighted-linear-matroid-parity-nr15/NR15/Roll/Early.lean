import NR15.Roll.Costs
import NR15.Roll.Lookup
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

theorem paid_pick : Paid F x (fun i => (x i).lookup) (time₀) := by
  have b : Budget (time₀) := fun i => ((w i).budget d).1
  have c (i) := ((w i).estimates d).1
  have k := paid_keys x b (fun i => (c i).cols)
  exact (Paid.input.snd.snd.snd.snd.fst.fst.pair k).seq
    (paid_reps _ b (fun i => (c i).cols) (fun i => (c i).small))

theorem paid_early : Paid F x (fun i => (x i).early) (time₀) := by
  have e := Paid.input (F:=F) (a:=x) (T:=time₀)
  have p := e.snd.snd.snd.snd
  exact (e.snd.fst.fst.snd.pair (p.fst.fst.pair p.snd)).seq
    ((NR15.Shuttle.paid_before' (fun i => ((x i).book.desk,(x i).series,(x i).values))
      (fun i => (w i).panel) (fun i => (w i).bulk.full.2.2.1)).mono
        (fun i => ((w i).estimates d).2))

theorem paid_data : Paid F x (fun i => (x i).data) (time₀) := by
  have b : Budget (time₀) := fun i => ((w i).budget d).1
  have c (i) := ((w i).estimates d).1
  have e := Paid.input (F:=F) (a:=x) (T:=time₀)
  have p : Fixed F (fun z : (((ℕ × ℕ) × Mem ℕ × Grid F) × ℕ) × ℕ =>
      if z.1.1.2.1 z.2 = z.2 then z.1.1.2.2 z.2 z.1.2 else 0) := by circuit
  have r := e.snd.fst.fst.fst.snd.snd.fst.fst.pair e.snd.snd.snd.snd.fst.fst
  exact (r.pair ((paid_pick d x w).pair (paid_early d x w))).seq
    (Fixed.left.fst.payRect Fixed.left.snd p _ b
      (fun i => ⟨(c i).rows,(c i).cols,(c i).size⟩))


end NR53.Wedge.Spin.Deferred.Nested.Returning
