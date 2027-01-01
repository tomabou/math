import FastLDMI.Audit.SheetLease.Patch
import FastLDMI.Tier.Tiny.Sweep

/-! # The processing loop uses the current working matrix at each call -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

open PrivateBatch Tier

section
variable {A I : Type}

def walk (p : A → I → Service V W K A) : A → List I → Service V W K A
  | x,[] => do
    let _ ← paid (Pulse.ref false)
    paid (Pulse.ref x)
  | x,i::l => do
    let _ ← paid (Pulse.ref true)
    let j ← paid (Pulse.ref i)
    let _ ← paid (Pulse.ref l)
    let y ← p x j
    walk p y l

variable [DecidableEq K]
theorem walk_eq (p : A → I → Service V W K A) (q : A → I → Pulse A)
    (e : ∀ x i, Verified (p x i) (q x i)) (x : A) (l : List I) :
    Verified (walk p x l) (Pulse.walk q x l) := by
  induction l generalizing x with
  | nil =>
    rw [walk,Pulse.walk]
    apply Verified.seq (unmodified _); intro _
    exact unmodified _
  | cons i l ih =>
    rw [walk,Pulse.walk]
    apply Verified.seq (unmodified _); intro _
    apply Verified.seq (unmodified _); intro j
    apply Verified.seq (unmodified _); intro _
    apply Verified.seq (e _ _); intro y
    exact ih _

end

variable [DecidableEq K] [Fintype V]
variable (G : MM.Kernels) (c : ℕ) (r : Axis V) (u : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (mate : V → V) (p q : V → ℤ)

def process (w : Tiny.Work V K) (h : V) := do
  let g ← paid (Pulse.ref x.m)
  let C ← paid (Tiny.getArea r g h)
  let y ← paid (Tiny.touched r J C)
  SheetLease.choose y (fun _ => do
    let d ← paid (Tiny.getPart r D C)
    let o ← patch G c r u C h x d mate p q (Tiny.query w)
    paid (Tiny.offer r C w o))
    (fun _ => paid (Pulse.ref w))

theorem process_eq (w : Tiny.Work V K) (h : V) :
    Verified (process G c r u x D J mate p q w h)
      (Tiny.process (External.patch G c) r u x D J mate p q w h) := by
  unfold process Tiny.process
  apply Verified.seq (unmodified _); intro g
  apply Verified.seq (unmodified _); intro C
  apply Verified.seq (unmodified _); intro y
  apply routed
  · apply Verified.seq (unmodified _); intro d
    apply Verified.seq (patch_eq _ _ _ _ _ _ _ _ _ _ _ _); intro o
    exact unmodified _
  · exact unmodified _

def sweep (X B : Matrix V V K) := do
  let y ← paid (Tiny.clone r x)
  let z ← paid (Pulse.ref (Tiny.Work.mk y X B))
  let l ← paid (Pulse.ref r.indices)
  walk (process G c r u x D J mate p q) z l

theorem sweep_eq (X B : Matrix V V K) :
    Verified (sweep G c r u x D J mate p q X B)
      (Tiny.sweep (External.patch G c) r u x D J mate p q X B) := by
  unfold sweep Tiny.sweep
  apply Verified.seq (unmodified _); intro y
  apply Verified.seq (unmodified _); intro z
  apply Verified.seq (unmodified _); intro l
  exact walk_eq _ _ (process_eq G c r u x D J mate p q) z l

theorem settled (X B : Matrix V V K) :
    let t := sweep G c r u x D J mate p q X B
    let a := Tiny.sweep (External.patch G c) r u x D J mate p q X B
    t.val = a.val ∧ Subcalls.elapsed t.tape = a.time ∧
      (t.calls.map fun j => j.old.time).sum ≤ a.time ∧
      ∀ j ∈ t.calls, (∃ L R, t.tape = L ++ j.issue.tape ++ R) ∧
        ∃ Q, Safe (History.begin j.matrix) j.issue.calls Q ∧ Q.Shows j.old.val.1 ∧
          ∀ i g a c, j.issue.calls = a ++ .retain i g :: c →
            ∃ P, Safe (History.begin j.matrix) a P ∧ P.row (P.head i) = some g ∧
              Q.row (P.head i) = some g := by
  obtain ⟨e,l⟩ := sweep_eq G c r u x D J mate p q X B
  have cost := exact_time e
  unfold Visible at l
  refine ⟨e.1,cost,?_,?_⟩
  · simpa only [Job.cost,cost] using l.covered
  · intro j mem
    obtain ⟨L,R,d⟩ := l.interval mem
    exact ⟨⟨L,R,by rw [← j.unfolds];exact d⟩,j.frozen⟩


end
end FastLDMI.Audit.SheetLease
