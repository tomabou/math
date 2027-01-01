import FastLDMI.Tier.Rewrite.Final
import FastLDMI.Tier.Rewrite.Balance

/-! # Detecting open and deferred components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


def selected (r : Axis V) (e : V ≃ Fin m) (T : Finset (Fin m)) : Pulse (Finset V) :=
  mask r fun i => do
    let j ← read e i
    bit T j

theorem selected_val (r : Axis V) (e : V ≃ Fin m) (T : Finset (Fin m)) :
    (selected r e T).val = pull e T := by
  ext i; simp [selected,mask_val,Axis.mem_bits,Pulse.read,Pulse.bit]

omit [Fintype V] in
theorem selected_time (r : Axis V) (e : V ≃ Fin m) (T : Finset (Fin m)) :
    (selected r e T).time ≤ 4 + r.len*11 :=
  mask_le r (n:=7) fun _ => le_rfl

variable [DecidableEq K]

def forkAt (x : Traverse.State V K) (i : V) : Pulse Bool := do
  let t ← ref x.nodes
  let z ← read t i
  let p ← eval (K:=K) (.atom .unpack) z
  view p (fun _ => ref false) fun q =>
    view q (fun _ => ref false) (fun _ => ref true)

def testRoot (r : Axis V) (x : Traverse.State V K) (i : V) : Pulse Bool := do
  let m ← ref x.m
  let h ← read m i
  let y ← equal r h i
  test y (fun _ => forkAt x i) (fun _ => ref false)

def testReal (x : Traverse.State V K) (D : Finset V) (i : V) : Pulse Bool := do
  let t ← bit D i
  test t (fun _ => do
    let m ← ref x.m
    let h ← read m i
    let b ← forkAt x h
    test b (fun _ => ref false) (fun _ => ref true)) (fun _ => ref false)

def roots (r : Axis V) (x : Traverse.State V K) := mask r (testRoot r x)
def real (r : Axis V) (x : Traverse.State V K) (D : Finset V) := mask r (testReal x D)

omit [Fintype V] [DecidableEq V] in
theorem forkAt_spec (x : Traverse.State V K) (i : V) :
    ((forkAt x i).val ↔ folded (x.nodes i)) ∧ (forkAt x i).time ≤ 32 := by
  simp only [forkAt,bind_time,bind_val,ref_val,ref_time,Pulse.read,eval]
  cases x.nodes i <;> simp [Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,folded]

theorem roots_val (r : Axis V) (x : Traverse.State V K) : (roots r x).val = frontier x := by
  ext i
  simp [roots,mask_val,Axis.mem_bits,testRoot,Pulse.read,equal,test_val,(forkAt_spec ..).1]

theorem real_val (r : Axis V) (x : Traverse.State V K) (D : Finset V) :
    (real r x D).val = physical x D := by
  ext i
  simp [real,mask_val,Axis.mem_bits,testReal,Pulse.read,bit,test_val,Bool.eq_false_iff,(forkAt_spec ..).1]

omit [Fintype V] in
theorem roots_time (r : Axis V) (x : Traverse.State V K) :
    (roots r x).time ≤ 4+r.len*64 := by
  apply mask_le r (n:=60)
  intro i
  have b := (forkAt_spec x i).2
  simp only [testRoot,bind_time,ref_time,ref_val,Pulse.read,equal,test_time]
  split <;> omega

omit [Fintype V] in
theorem real_time (r : Axis V) (x : Traverse.State V K) (D : Finset V) :
    (real r x D).time ≤ 4+r.len*64 := by
  apply mask_le r (n:=60)
  intro i
  have b := (forkAt_spec x (x.m i)).2
  simp only [testReal,bind_time,bind_val,ref_time,ref_val,Pulse.read,bit,test_time]
  split
  · split <;> omega
  omega

end
end FastLDMI.Tier.Install
