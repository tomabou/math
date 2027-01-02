import NR15.Split.Working
import NR15.Flag.PushReady
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

namespace Lift
open NR15.Run NR15.Flag.StaticCost

def same (n : ℕ) : Maps := (tab 0 n id,tab 0 n id)
theorem mapped_same (n : ℕ) : Mapped (Equiv.refl (Fin n)) (same n) :=
  ⟨fun j => tab_in _ _ j.isLt,fun j => tab_in _ _ j.isLt⟩

abbrev Job (F : Type) := ℕ × Deck F × Mem ℕ × Input F

def job (h : Pitch) (i n p r : ℕ) (v : Bunch F) : Job F :=
  (i,v.2.1,v.2.2,start h i n p r h.rows v.1)

abbrev Wire (F : Type) := (Job F × Lens.Request F × Lens.Two F) × Mem ℕ

def write (y : Wire F) : Bunch F :=
  let i := y.1.1.1
  let l := live y.1.1.2.2.2
  let a := y.1.2.1
  let z := y.1.2.2
  let b : Box F := ((z.1.1,l.2.1),((z.2.2.1,a.2.1.1.tape),z.1.2.1.cut),l.2.2.2.2.1)
  ((z.1.2,z.2.1,l.2.2),deposit i y.1.1.2.1 (y.2,y.2) b,Stack.push y.1.1.2.2.1 i)

def run (x : Job F) : Bunch F :=
  write ((x,data x.2.2.2),tab 0 x.2.2.2.1.1 id)

theorem fixed_write : Fixed F (write (F:=F)) := by
  unfold write deposit Stack.push live
  circuit

variable {ι : Type*} {δ : ℝ}
set_option maxHeartbeats 850000 in
theorem paid_run (X : ι → Job F) (dt : 0 < δ) (a : ∀ i, Ready (X i).2.2.2)
    (w : ∀ i, (X i).2.2.2.1.1 ≤ Lift.N (X i).2.2.2) (B : ι → ℕ) :
    Paid F X (fun i => run (X i))
      (fun i => envelope δ (Lift.N (X i).2.2.2) (Lift.H (X i).2.2.2) (Lift.M (X i).2.2.2) (B i) 0) := by
  let T := fun i => envelope δ (Lift.N (X i).2.2.2) (Lift.H (X i).2.2.2) (Lift.M (X i).2.2.2) (B i) 0
  have b : Budget T := fun i => ((a i).sh.bounds dt).one.trans ((a i).sh.envelope_base dt)
  have v : ∀ i, ((X i).2.2.2.1.1:ℝ) ≤ T i := fun i =>
    (Nat.cast_le.mpr (w i)).trans (((a i).sh.bounds dt).width.trans ((a i).sh.envelope_base dt))
  have id₀ := (show Fixed F (fun y : Job F => y.2.2.2.1.1) by circuit).payTab
    (.num 0) (show Fixed F (fun y : Job F × ℕ => id y.2) by circuit) X b v
  have p := (show Fixed F (fun y : Job F => y.2.2.2) by circuit).paid X b
  exact ((Paid.input.pair (p.seq (paid _ dt a B))).pair id₀).thenFixed fixed_write b

end Lift


end NR15.Stairs
