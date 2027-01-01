import FastLDMI.Hunt.Action
import FastLDMI.Pulse.Matrix

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

open Motion Polar Pulse

def project (v : Axis V) (q : V → ℤ) (p : ℤ) (f : V → K) := tab v fun i => do
  let x ← read q i
  let y ← intEq x p
  test y (fun _ => read f i) (fun _ => ref 0)

def priceCell (q : V → ℤ) (o : V → V → Pulse K) (i j : V) := do
  let x ← read q i
  let y ← read q j
  let z ← intAdd x y
  let e ← intEq z 0
  test e (fun _ => o i j) (fun _ => ref 0)

variable {m : V → V} {B : Matrix V V K} {p : ℤ} {f : V → K} {d : Decision V K}
  {o : V → V → Pulse K}

structure TableReader (B : Matrix V V K) (o : V → V → Pulse K) : Prop where
  val : ∀ i j, (o i j).val = B i j
  time : ∀ i j, (o i j).time ≤ 224

theorem TableReader.matrix (B : Matrix V V K) : TableReader B (Pulse.cell B) :=
  ⟨fun _ _ => rfl,fun _ _ => by rw [cell_time]; decide⟩

theorem TableReader.tight (g : TableReader B o) (m : V → V) (q : V → ℤ) (p : ℤ) (f : V → K) :
    Code.Reads (contacts m B q p f) (priceCell q o) := by
  constructor
  · intro i j
    simp only [priceCell,bind_val,Pulse.read,intAdd,intEq,test_val,ref_val,decide_eq_true_eq,
      g.val,contacts,tight_apply]
  · intro i j
    simp only [priceCell,bind_time,Pulse.read,intAdd,intEq,test_time,ref_time]
    have := g.time i j
    split <;> omega

theorem projected (v : Axis V) (m : V → V) (B : Matrix V V K)
    (q : V → ℤ) (p : ℤ) (f : V → K) :
    (project v q p f).val = (contacts m B q p f).c := by
  simp only [project,tab_val,bind_val,Pulse.read,intEq,test_val,ref_val,decide_eq_true_eq,contacts]

theorem project_le (v : Axis V) (q : V → ℤ) (p : ℤ) (f : V → K) :
    (project v q p f).time ≤ 4+v.len*17 := by
  refine tab_le v (n:=13) ?_
  intro i; simp only [bind_time,Pulse.read,intEq,test_time,ref_time]; split <;> decide

def execute (v : Axis V) (C : Finset V) (m : V → V) (o : V → V → Pulse K)
    (q : V → ℤ) (p : ℤ) (f : V → K) (seed : V) := do
  let y ← project v q p f
  search v C m (priceCell q o) y seed

theorem paid (v : Axis V) (seed : V) (u : Ready m B q p f C) (r : TableReader B o) :
    (execute v C m o q p f seed).Ensures (Action m B q p f C)
      (70100*(v.len+1+Code.pairs m C)) := by
  unfold execute
  exact (Pulse.fixed (projected v m B q p f) (project_le v q p f)
    (u.run v seed (r.tight m q p f))).mono (by omega)

theorem concrete (v : Axis V) (seed : V) (u : Ready m B q p f C) :
    (execute v C m (Pulse.cell B) q p f seed).Ensures (Action m B q p f C)
      (70100*(v.len+1+Code.pairs m C)) :=
  paid v seed u (TableReader.matrix B)


end
end FastLDMI.Hunt
