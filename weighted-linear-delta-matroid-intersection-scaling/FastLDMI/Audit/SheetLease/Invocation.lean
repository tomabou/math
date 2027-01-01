import FastLDMI.Audit.SheetLease.Descriptor
import FastLDMI.Audit.PrivateBatch.Layout
import FastLDMI.External.Main

/-! # Actual arguments and operations of a shear call in the external updater -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

open PrivateBatch CellOrigin Subcalls
variable [DecidableEq K]

structure Job (V W K : Type) where
  rows : Descriptor V
  cols : Descriptor W
  region : Finset V
  changed : Finset V
  original : List (Unroll.Event V K)
  script : List (Unroll.Event V K)
  cap : ℕ
  threshold : ℕ
  reverse : Bool
  matrix : Matrix V W K

namespace Job
variable (j : Job V W K)

def axes := Descriptor.get j.rows
def width := Descriptor.get j.cols

def old := External.take j.axes j.width j.region j.changed j.original j.script
  j.cap j.threshold j.reverse j.matrix

def listing := Pulse.collect j.axes j.region

def order := Pulse.test j.reverse (fun _ => Pulse.ref j.script)
    (fun _ => Shear.rev j.script [])

def issue : Line V W K (Packet V W K) := do
  let l ← paid j.listing
  let r ← paid j.order
  run j.axes j.width j.region j.changed l j.original j.cap j.threshold j.reverse r j.matrix

theorem same : Same j.issue j.old := by
  unfold issue old External.take Shear.drive
  apply Correct.seq (kept _); intro l
  apply Correct.seq (kept _); intro r
  rw [← Rows.run_eq]
  exact mirrors _ _ _ _ _ _ _ _ _ _ _

theorem frozen :
    ∃ Q, Safe (History.begin j.matrix) j.issue.calls Q ∧ Q.Shows j.old.val.1 ∧
      ∀ i g a c, j.issue.calls = a ++ .retain i g :: c →
        ∃ P, Safe (History.begin j.matrix) a P ∧ P.row (P.head i) = some g ∧
          Q.row (P.head i) = some g := by
  obtain ⟨Q,u,d⟩ := clean j.axes j.width j.region j.changed j.listing.val j.original
    j.cap j.threshold j.reverse j.order.val j.matrix _ (History.begins _)
  refine ⟨Q,u,by rw [← j.same.1];exact d,?_⟩
  intro i g a c e
  change Safe (History.begin j.matrix) j.issue.calls Q at u
  rw [e] at u
  exact u.pinned

def expand : Item → Isolated.Piece
  | .unit e => .single e
  | .expr p => .call p

def block : Isolated.Trace (Packet V W K) := ⟨j.issue.val,j.issue.tape.map expand⟩

theorem unfolds : j.block.items.map item = j.issue.tape := by
  have h : item ∘ expand = id := by funext i;cases i <;> rfl
  change (j.issue.tape.map expand).map item = _
  rw [List.map_map,h,List.map_id]

theorem cost : j.block.time = j.old.time := by
  rw [← mapped,j.unfolds]
  exact exact_time j.same

end Job

abbrev Service (V W K A : Type) := PrivateBatch.Book (Job V W K) A

variable {A B : Type}

def Verified (q : Service V W K A) (p : Pulse A) :=
  Same q p ∧ Visible Job.block q

theorem Verified.seq {q : Service V W K A} {p : Pulse A} (h : Verified q p)
    {f : A → Service V W K B} {g : A → Pulse B}
    (k : ∀ a, Verified (f a) (g a)) : Verified (q >>= f) (p >>= g) :=
  ⟨h.1.seq (fun a => (k a).1),Visible.seq h.2 (fun a => (k a).2)⟩

theorem unmodified (p : Pulse A) : Verified (V:=V) (W:=W) (K:=K) (paid p) p :=
  ⟨kept _,.paid _⟩

def take (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (b : Bool) (A : Matrix V W K) :=
  send Job.block (Job.mk (Descriptor.save v) (Descriptor.save w) C D s r k t b A)

theorem used (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (b : Bool) (A : Matrix V W K) :
    Verified (take v w C D s r k t b A) (External.take v w C D s r k t b A) := by
  let j := Job.mk (Descriptor.save v) (Descriptor.save w) C D s r k t b A
  have h : j.old = External.take v w C D s r k t b A := by
    simp only [Job.old,Job.axes,Job.width,j,Descriptor.restore]
  rw [← h]
  refine ⟨⟨j.same.1,?_⟩,Visible.send _⟩
  change elapsed (j.block.items.map item) + 0 = j.old.time
  rw [Nat.add_zero,mapped,j.cost]

theorem routed (a : Bool) {p q : Unit → Service V W K A} {u r : Unit → Pulse A}
    (x : Verified (p ()) (u ())) (y : Verified (q ()) (r ())) :
    Verified (SheetLease.choose a p q) (Pulse.test a u r) := by
  refine ⟨choose_correct _ x.1 y.1,?_⟩
  cases a with
  | true => exact Layout.prepend x.2 (units [.load,.branch])
  | false => exact Layout.prepend y.2 (units [.load,.branch])


end
end FastLDMI.Audit.SheetLease
