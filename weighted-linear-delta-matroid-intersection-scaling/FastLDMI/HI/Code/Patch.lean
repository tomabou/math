import FastLDMI.HI.Code.Entries

/-!
# Persistent updates of sparse sets of rows and columns
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R A : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "E" => BorderInput W K
local notation "D" => DeleteInput W K

def patch {b : A → Mat W K} {s : A → Finset W} {val : A → Mat W K}
    (base : Cell z K b 100)
    (marked : Cell z K (fun p : A × W => p.2 ∈ s p.1) 500)
    (entry : Cell z K (fun p : (A × W) × W => val p.1.1 p.1.2 p.2) 32000) :
    Plan z K (fun x => refresh (b x) (s x) (val x))
      (fun x => 100000*(N + N * (s x).card)) := by
  let mask : Plan z K s (fun _ => 1+(4+z.axis.len*(500+6))) :=
    (Plan.mask .vertex marked).cast (fun _ => by ext; simp)
  refine ⟨_,.refresh base.plan.run mask.run entry.plan.run,fun a => ?_⟩
  apply (Nat.add_le_add (Nat.add_le_add (base.le a) (mask.le a))
    (refresh_le (s := s a) z.axis (t := fun i j => entry.time ((a,i),j))
      (fun _ _ => entry.le _))).trans
  rw [axis_len,size,Nat.mul_comm (s a).card]
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_add,Nat.one_mul]
  rw [mul_left_comm (Fintype.card W) 32000,mul_left_comm (Fintype.card W) 4]
  omega

def insDirty (p : E) := insRows p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1

def insMarks : Cell z K (fun x : E × W => x.2 ∈ insDirty K x.1) 500 := by
  let a := Cell.left z K E W
  let i := Cell.right z K E W
  let M := a.fst
  let H := a.snd.fst
  let b := a.snd.snd.fst
  let r := a.snd.snd.snd.fst
  let c := a.snd.snd.snd.snd.fst
  let nz := ((M.entry i i).use .isZero).not
  let inner := (H.hasV i).and ((M.entry c i).use .isZero).not
  let cells := (i.eqV b).or ((i.eqV r).or (nz.or inner))
  exact (cells.cap (m := 500) (of_decide_eq_true rfl)).cast (fun x => by
    simp [insDirty,insRows])

def delDirty (p : D) := stripRows p.1 p.2.1 p.2.2

def delMarks : Cell z K (fun x : D × W => x.2 ∈ delDirty K x.1) 500 := by
  let a := Cell.left z K D W
  let i := Cell.right z K D W
  let b := a.snd.fst
  let r := a.snd.snd
  let nz := ((a.fst.entry i r).use .isZero).not
  let cells := (i.eqV b).or ((i.eqV r).or nz)
  exact (cells.cap (m := 500) (of_decide_eq_true rfl)).cast (fun x => by
    simp [delDirty,stripRows])

def insertMatrix :
    Plan z K (fun p : E =>
      insertPair p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (fun p => 100000*(N + N * (insDirty K p).card)) := by
  let f := (Cell.input z K E).fst
  apply (patch z K (b := fun p : E => p.1) (s := insDirty K)
    (val := fun p => pivot (bordered K p) p.2.2.1 p.2.2.2.1)
    (f.cap (of_decide_eq_true rfl)) (insMarks z K)
    ((insertCell z K).cap (of_decide_eq_true rfl))).cast
  exact fun _ => ins_rows ..

def stripMatrix :
    Plan z K (fun p : D => strip p.1 p.2.1 p.2.2)
      (fun p => 100000*(N + N * (delDirty K p).card)) := by
  let f := (Cell.input z K D).fst
  apply (patch z K (b := fun p : D => p.1) (s := delDirty K)
    (val := fun p => strip p.1 p.2.1 p.2.2)
    (f.cap (of_decide_eq_true rfl)) (delMarks z K) (stripCell z K)).cast
  exact fun _ => strip_rows ..

end FastLDMI.HI.Code
