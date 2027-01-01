import FastLDMI.Shear.Run

/-! # Transferring ownership through the recursive shear -/

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Audit.Mutation
open Arbor Polar Unroll Isle Small Shade Veil Pulse Small.Code
noncomputable section
set_option maxHeartbeats 75000
set_option synthInstance.maxSize 2200

variable {V K W : Type} [DecidableEq V] [Field K]


open Shear
namespace Rows

/-- The old row directory is absent from this signature. The continuation
either has one frozen row reference or adds no term. -/
def finish (v : Axis V) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (record : (V → K) → List (Term V W K) → Pulse (List (Term V W K)))
    (p : Packet V W K) := do
  let B ← Pulse.fst p
  let t ← Pulse.snd p
  let r ← Pulse.fst t
  let M ← Pulse.snd t
  let d ← Shear.follow v C l f M
  let N ← Shear.replace v M h d
  let q ← record d r
  let z ← Pulse.join q N
  Pulse.join B z

/-- Preserve the test charged by the return path of `Shear.deliver`. -/
def save (g : W → K) (d : V → K) (r : List (Term V W K)) :=
  Pulse.test true (fun _ => do
    let y ← Pulse.join g d
    Pulse.cons y r) (fun _ => ref r)

def skip (_ : V → K) (r : List (Term V W K)) :=
  Pulse.test false (fun _ => ref r) (fun _ => ref r)

variable [DecidableEq K]

/-- Only the carrier branch needs the original row, so read its
reference before relinquishing the directory. Sparse hits allocate new
rows by tabulation and overwrite directory entries. -/
def transfer (v : Axis V) (w : Axis W) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (descend : Matrix V W K → Pulse (Packet V W K)) (carry : Bool)
    (A : Matrix V W K) :=
  Pulse.test carry (fun _ => do
    let g ← Pulse.read A h
    let B ← ref A
    let p ← descend B
    finish v C l h f (save g) p) (fun _ => do
    let B ← Shear.sparse w l h f A
    let p ← descend B
    finish v C l h f skip p)

private theorem same {D : Type} {a b : Pulse D}
    (v : a.val = b.val) (t : a.time = b.time) : a = b := by
  cases a
  cases b
  congr

theorem transfer_eq (v : Axis V) (w : Axis W) (C : Finset V) (l : List V) (h : V) (f : V → K)
    (descend : Matrix V W K → Pulse (Packet V W K)) (carry : Bool)
    (A : Matrix V W K) :
    transfer v w C l h f descend carry A = (do
      let B ← Pulse.test carry (fun _ => ref A) (fun _ => Shear.sparse w l h f A)
      let p ← descend B
      Shear.deliver v C l h f carry A p) := by
  cases carry <;> apply same
  all_goals
    simp only [transfer,finish,skip,save,Shear.deliver,bind_val,bind_time,test_time,test_val,
      Bool.false_eq_true, if_false, if_true, ref_val, ref_time, Pulse.read]
    all_goals omega

/-- A recursion using each matrix directory once. -/
def run (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) : List (Event V K) → Matrix V W K → Pulse (Packet V W K)
  | [], A => Shear.first v C A
  | o :: r, A => do
    let h ← ref o.hub
    let F ← ref o.scope
    let a ← Shear.buried l D s k F
    Pulse.test a (fun _ => run v w C D l s k t b r A) fun _ => do
      let f ← Shear.delta v b o
      let carry ← Shear.news v l D t o
      transfer v w C l h f (run v w C D l s k t b r) carry A

theorem run_eq (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) (r : List (Event V K)) :
    run v w C D l s k t b r = Shear.run v w C D l s k t b r := by
  induction r with
  | nil => funext A; rw [run,Shear.run]
  | cons o r ih =>
    funext A
    rw [run,Shear.run]
    simp only [ih,transfer_eq]

end Rows

end
end FastLDMI.Audit.Mutation
