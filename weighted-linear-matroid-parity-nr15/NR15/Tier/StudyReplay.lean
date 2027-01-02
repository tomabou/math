import NR15.Tier.TinyBudget
import NR15.Tier.StudyExpose
import NR15.Tier.WireBridge

/-! Simultaneous, paid recovery of the test in the compact
output and at the old exposed surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Front Wedge Classical
open Packing PlateUse Level NR15.Trace NR53.Branched
open Wire.Reader (cabinet Image run clean)
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {root mate : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {Z : Depot F} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {d a : Mem ℕ}

abbrev Ticket (F : Type) := Depot F × Mem ℕ × Mem F
def schedule (x : Ticket F) : Tiny.Task F := (Print.file (cabinet x.1),x.2)
def compact (x : Ticket F) := Tiny.table (schedule x)
def tested (x : Ticket F) := out (cabinet x.1) (compact x)
def recovery (x : Ticket F) := (compact x,tested x)
def invoice (x : Ticket F) := Wire.Reader.bill (start x.1 0) + indexed x.1

theorem replayed (c : Print.Effective (cabinet Z) T D g root M)
    (s : Wire.Reader.Source (cabinet Z) root A u) (w : Mates root mate)
    (k : ∀ i, d i.val = (mate i).val) (f : Mem F) :
    let x := (Z,d,f)
    ∃ U : Axes F root, Model (cabinet Z) mate (fun _ => 0) U T A (entries n (cabinet Z)) ∧
      fetch n (compact x) = U.cov (fetch n f) ∧
      ∀ i, fetch n (tested x) ⬝ᵥ u i = f i.val := by
  obtain ⟨_,U,q,y⟩ := visible c s w
  have z : ∀ i : Fin n, TrueBelow ((cabinet Z).2 i.val) := fun i => (s.model.valid i).below
  have h : fetch n (compact (Z,d,f)) = U.cov (fetch n f) := by
    rw [q.out]
    exact funext (Tiny.restored (Tiny.Effective c) w z k)
  exact ⟨U,q,h,y _ _ h⟩

structure Available (x : Ticket F) : Prop where
  sound : Sound (width (cabinet x.1)) (cabinet x.1)
  fit : ∀ i, i < width (cabinet x.1) → Tiny.Fit (Tiny.initial (schedule x) i)
  cost : Tiny.cost (schedule x) ≤ indexed x.1

theorem available (c : Print.Effective (cabinet Z) T D g root M)
    (s : Wire.Reader.Source (cabinet Z) root A u) (w : Mates root mate)
    (k : ∀ i, d i.val = (mate i).val) (r : runsReady Z) (f : Mem F) :
    Available (Z,d,f) := by
  have z : ∀ i : Fin n, TrueBelow ((cabinet Z).2 i.val) := fun i => (s.model.valid i).below
  refine ⟨?_,fun i l => Tiny.ok (Tiny.Effective c) w z k ⟨i,l.trans_eq c.sound.dim⟩,
    (Tiny.cost_bound (Tiny.Effective c) w z k).trans (indexed_bound r)⟩
  change Sound (width (cabinet Z)) _
  rw [c.sound.dim]
  exact c.sound

theorem invoiced (x : Ticket F) :
    Wire.Reader.bill (start x.1 0) ≤ invoice x ∧ indexed x.1 ≤ invoice x := by
  have q := Wire.Reader.roomBill.nonneg (start x.1 0)
  exact ⟨le_add_of_nonneg_right (by unfold indexed;positivity),le_add_of_nonneg_left q⟩

theorem paid_recovery {I : Type*} (x : I → Ticket F) (h : ∀ i, Available (x i)) :
    Paid F x (fun i => recovery (x i)) (fun i => invoice (x i)) := by
  let T := fun i => invoice (x i)
  have b : Budget T := fun i => (Wire.Reader.roomBill _).trans (invoiced _).1
  have v := Paid.input (F:=F) (a:=x) (T:=T)
  have q := ((show Fixed F (fun z : Ticket F => start z.1 0) by circuit).paid x b).seq
    ((Wire.Reader.paid (fun i => start (x i).1 0) (fun i => width (cabinet (x i).1))
      (fun i => (h i).sound)).mono (fun i => (invoiced _).1))
  have t : Paid F x (fun i => compact (x i)) T := by
    apply (q.fst.pair v.snd).seq
    exact (Tiny.paid (fun i => schedule (x i)) (fun i => (h i).fit)).mono
      (fun i => (h i).cost.trans (invoiced _).2)
  refine t.pair ((q.pair t).seq ?_)
  exact (Pull.pay (fun i => (run (cabinet (x i).1),compact (x i))) (fun _ => Nat.succ_pos _)).mono
    (fun i => (pull_bound (h i).sound _).trans
      ((Wire.Reader.equal_bill _).le.trans (invoiced _).1))

end NR15.Tier.Study
