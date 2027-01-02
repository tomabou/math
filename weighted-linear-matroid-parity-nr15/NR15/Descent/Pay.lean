import NR15.Descent.Input

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {v v' : Pursuit.Job F} {A : Mem Chain.Strip}

theorem pay_choose (a : ι → Ask F) (h : Budget T)
    (l : ∀ i, (size (a i):ℝ)+1 ≤ T i) :
    Paid F a (fun i => choose (a i)) T := by
  have q : Fixed F (scanAt (F:=F)) := by unfold scanAt Slope.scan; circuit
  exact (q.paid a h).seq (paid_locate.app h fun i => by
    rw [Nat.cast_add,Nat.cast_one]
    exact l i)

theorem pay_load (a : ι → Call F) (h : Budget T)
    (l : ∀ i, (size (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => load (a i)) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have v := (show Fixed F (scanAt (F:=F)) by unfold scanAt Slope.scan; circuit)
  have s := (x.fst.seq (v.paid _ h)).seq (paid_tally.app h l)
  have q := ((show Fixed F (first (F:=F)) by unfold first; circuit).paid a h).seq
    (paid_head _ h l)
  have u : Fixed F (fun r : (Call F × Mem ℕ) × Bank.Page =>
      ((((r.1.1.1.1.1,r.2.1,r.1.2 (r.1.1.1.2.1.pin (r.1.1.2-1))),r.1.1.1.1.2),
        r.1.1.1.2,(0,empty),r.1.1.2) : Pursuit.Job F)) := by
    unfold empty Actual.Middle.Pencil.pin Actual.Middle.Pencil.segment
    circuit
  exact ((x.pair s).pair q).thenFixed u h

theorem pay_send : Bill F (send (F:=F)) := by
  apply Bill.uniform
  intro I a b t e
  have h : Budget t := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (e i).1
  choose v w using fun i => (e i).2
  have q := (pay_load a h (fun i => (le_add_of_nonneg_right zero_le_one).trans (e i).1)).seq
    (series_bill.paid (fun i => (w i).1))
  have u : Fixed F (fun r : Call F × Pursuit.Job F => take r.1 r.2) := by
    unfold take target Chain.strip scale
    circuit
  exact ((Paid.input.pair q).thenFixed u h).congr fun i => (w i).2.symm

end NR15.Descent
