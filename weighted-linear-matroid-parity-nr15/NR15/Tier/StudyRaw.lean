import NR15.Tier.StudyReplay

/-! The compact terminal book reads the actual, untrimmed
stacks. A reset replay needs no empty-cell normalization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Front Wedge Classical
open Packing PlateUse Level NR15.Trace NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {Z : Depot F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d : Mem ℕ} {y : Fin n → ℤ} {K : Matrix (Fin n) (Fin n) F}

abbrev board (Z : Depot F) := Branched.start Z 0
def raw (x : Ticket F) : Tiny.Task F := (Print.file (board x.1),x.2)
def passed (x : Ticket F) := Tiny.table (raw x)

structure Issued (x : Ticket F) : Prop where
  sound : Sound (width (board x.1)) (board x.1)
  fit : ∀ i, i < width (board x.1) → Tiny.Fit (Tiny.initial (raw x) i)
  cost : Tiny.cost (raw x) ≤ indexed x.1

theorem issue (c : Print.Exact (board Z) T D g root M)
    (z : ∀ i : Fin n, TrueBelow ((board Z).2 i.val)) (w : Mates root mate)
    (k : ∀ i, d i.val = (mate i).val) (r : runsReady Z) (a : Mem F) :
    Issued (Z,d,a) := by
  refine ⟨?_,fun i l => Tiny.ok (Tiny.Exact c) w z k ⟨i,l.trans_eq c.sound.dim⟩,
    (Tiny.cost_bound (Tiny.Exact c) w z k).trans ?_⟩
  · change Sound (width (board Z)) _
    rw [c.sound.dim]
    exact c.sound
  have m : Tiny.load (board Z) = Tiny.load (Wire.Reader.clean (board Z)) :=
    sum_congr rfl fun i _ => (Wire.Reader.piles_same (x:=board Z) rfl i).runs_eq _ _
  rw [m]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (streaks Z r)) _)) (by positivity)) _

theorem paid_passed {I : Type*} (x : I → Ticket F) (h : ∀ i, Issued (x i)) :
    Paid F x (fun i => passed (x i)) (fun i => invoice (x i)) := by
  let T := fun i => invoice (x i)
  have b : Budget T := fun i => (Wire.Reader.roomBill _).trans (invoiced _).1
  have v := Paid.input (F:=F) (a:=x) (T:=T)
  have q := ((show Fixed F (fun z : Ticket F => board z.1) by circuit).paid x b).seq
    ((Print.paid_file (fun i => width (board (x i).1)) (fun i => board (x i).1)
      (fun i => (h i).sound)).mono (fun i => (Wire.Reader.charge _).trans (invoiced _).1))
  exact (q.pair v.snd).seq ((Tiny.paid (fun i => raw (x i)) (fun i => (h i).fit)).mono
      (fun i => (h i).cost.trans (invoiced _).2))

theorem passed_eq (c : Print.Exact (board Z) T D g root M)
    (z : ∀ i : Fin n, TrueBelow ((board Z).2 i.val)) (w : Mates root mate)
    (k : ∀ i, d i.val = (mate i).val) {U : Axes F root}
    (m : Model (board Z) mate (fun _ => 0) U T A K) (a : Mem F) :
    fetch n (passed (Z,d,a)) = U.cov (fetch n a) := by
  rw [m.out]
  exact funext (Tiny.restored (Tiny.Exact c) w z k)

end NR15.Tier.Study
