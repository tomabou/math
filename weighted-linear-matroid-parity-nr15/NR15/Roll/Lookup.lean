import NR15.Roll.Entry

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


theorem paid_reps (A : I → Marks) (b : Budget T) (q : ∀ i, (Q i : ℝ) ≤ T i)
    (c : ∀ i, (Q i:ℝ)*((Q i:ℝ)+1) ≤ T i) :
    Paid F (fun i => (Q i,A i)) (fun i => reps (Q i) (A i)) T := by
  let U := fun i => (Q i:ℝ)+1
  have e : Budget U := fun _ => le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine Paid.tabulate (n:=Q) (base:=fun _ => 0) (f:=fun i j => last (A i) (A i j) (Q i))
    b e 1 (fun i => by simpa using c i) Paid.input.fst ((Fixed.num 0).paid _ b) ?_
  have p : Fixed F (fun x : (((ℕ × Marks) × ℕ) × ℕ) × ℕ =>
      if twin (x.1.1.1.2 x.1.2) (x.1.1.1.2 x.1.1.2) then x.1.2 else x.2) := by
    unfold twin
    circuit
  exact Fixed.left.fst.payScan (.num 0) p _ (fun i => e i.1)
    (fun i => le_add_of_nonneg_right zero_le_one)

theorem paid_keys (X : I → Entry F) (b : Budget T) (q : ∀ i, ((X i).series:ℝ) ≤ T i) :
    Paid F X (fun i => keys (X i).note (X i).outline) T := by
  have o : Fixed F (fun z : Entry F × ℕ => Runs.tip z.1.outline z.2) := by
    unfold Runs.tip Postorder.Split.cut
    circuit
  have w : Fixed F (fun z : Entry F × ℕ => z.1.note) := by circuit
  let x := Fixed.var (F:=F) (X:=Entry F)
  have y := w.fst.fst.fst.fst.fst
  have r := y.snd.snd.get o
  have high := r.lt y.fst.fst
  have addr := Desk.fixed_now w.fst.fst.snd (Notice.fixed_boss w o)
  have p : Fixed F (fun z : Entry F × ℕ => kind z.1.note (Runs.tip z.1.outline z.2)) := by
    have k : Fixed F (fun z : Bool × ℕ × ℕ => (z.1,if z.1 then z.2.1 else z.2.2)) := by circuit
    exact (high.pair (r.pair addr)).seq k
  exact x.snd.snd.snd.snd.fst.fst.payTab ((Fixed.bit false).pair (.num 0)) p X b q


end NR53.Wedge.Spin.Deferred.Nested.Returning
