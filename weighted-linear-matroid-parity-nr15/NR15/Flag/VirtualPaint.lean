import NR15.Flag.VirtualIndices
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch
open NR53.Postorder.Split NR53.Contacts.Remap
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m i j k l o t d : ℕ}
  {σ : Mem ℕ} {D : Table}
local notation "at₀" => NR53.Postorder.Split.cut


open NR15.Run
variable {ι : Type*} {T : ι → ℝ}
abbrev Brush := (ℕ × Table) × Mem ℕ

theorem paid_pointer (x : ι → Table × ℕ) (t : Budget T)
    (h : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => pointer (x i).1 (x i).2) T := by
  have a : Fixed F (fun y : ((Table × ℕ) × ℕ) × ℕ =>
      assess y.1.1.1 y.1.1.2 y.1.2 y.2) := by
    unfold assess NR53.Postorder.Split.cut
    circuit
  exact Fixed.var.fst.fst.payScan (.num 0) a x t h

theorem paid_color (x : ι → Brush) (t : Budget T)
    (h : ∀ i, ((x i).1.1:ℝ)*((x i).1.2.1+1) ≤ T i) :
    Paid F x (fun i => color (x i).1.1 (x i).1.2 (x i).2) T := by
  let n := fun i => (x i).1.1
  let s := fun i => scan (fun _ => 0) (pigment (x i).1.2 (x i).2)
  let w := fun i => ((x i).1.2.1:ℝ)+1
  have g : Budget w := fun _ => le_add_of_nonneg_left (by positivity)
  refine Paid.loop (n:=n) (s:=s) t g 1 ?_ (Fixed.var.fst.fst.paid _ t)
    ((Fixed.num 0).empty.paid _ t) ?_
  · simpa [n,w] using h
  let z := fun j : NR53.Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have u : Budget (fun j : NR53.Tick n => w j.1) := fun _ => g _
  have a : Fixed F (fun y : (Brush × ℕ) × Mem ℕ => (y.1.1.1.2,y.1.2)) := by circuit
  have e := (a.paid z u).seq (paid_pointer _ u (fun _ => le_add_of_nonneg_right zero_le_one))
  have v : Fixed F (fun y : ((Brush × ℕ) × Mem ℕ) × ℕ =>
      store y.1.2 (y.1.1.1.2 y.1.1.2) y.2) := by circuit
  exact (Paid.input.pair e).thenFixed v u

theorem paid_divide (x : ι → ℕ × Mem ℕ) (t : Budget T)
    (h : ∀ i, ((x i).1:ℝ) ≤ T i)
    (b : ∀ i, ((divide (x i).1 (x i).2).1:ℝ) + 1 ≤ T i) :
    Paid F x (fun i => divide (x i).1 (x i).2) T := by
  have a : Fixed F (fun y : (ℕ × Mem ℕ) × ℕ => newGroup y.1.2 y.2) := by
    unfold newGroup
    circuit
  have v := Fixed.var.fst.enumerate a x t h
  have q : Fixed F (fun y : ℕ × Ids => y.2.1 + 1) := by circuit
  have c : Fixed F (fun y : (ℕ × Ids) × ℕ =>
      ((0,if y.2 = y.1.2.1 then y.1.1 else y.1.2.2 y.2) : ℕ × ℕ)) := by circuit
  refine v.fst.pair (((Fixed.var.fst.paid x t).pair v).seq
    (q.payTab ((Fixed.num 0).pair (.num 0)) c _ t ?_))
  intro i
  rw [Nat.cast_add,Nat.cast_one]
  exact b i

abbrev Pages₀ := (ℕ × Table) × Mem ℕ × Mem ℕ × Mem ℕ
theorem paid_indices (x : ι → Pages₀) (t : Budget T)
    (h : ∀ i, ((x i).1.2.1:ℝ)*((x i).1.1+1) ≤ T i) :
    Paid F x (fun i => indices (x i).1.1 (x i).1.2 (x i).2.1 (x i).2.2.1 (x i).2.2.2) T := by
  have v : Fixed F (fun y : Pages₀ × ℕ × ℕ =>
      readRow y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2.1 y.2.2) := by
    unfold readRow NR53.Postorder.Split.cut
    circuit
  exact Flat.copy (f:=fun y : Pages₀ => readRow y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
    x (Fixed.num 0) Fixed.var.fst.snd.fst Fixed.var.fst.fst v t h

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

