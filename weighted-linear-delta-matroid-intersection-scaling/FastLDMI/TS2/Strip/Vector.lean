import FastLDMI.TS2.Strip.Call

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

def coord (a b : K) (x y : V → K) (i : V) := do
  let u ← read x i
  let v ← read y i
  let p ← fmul a v
  let q ← fmul b u
  fsub p q

def vector (u : Axis V) (f : V → K) (x : Rope V K) := do
  let w ← dot f x
  let a ← Pulse.fst w
  let b ← Pulse.snd w
  let y ← row u Pulse.fst x
  let z ← row u Pulse.snd x
  tab u (coord a b y z)

theorem vector_val (u : Axis V) (f : V → K) (x : Rope V K) :
    (vector u f x).val = wedge f (one x) (two x) := by
  ext i
  simp only [vector,bind_val,dot_val,Pulse.fst,Pulse.snd,left_row,right_row,
    tab_val,coord,Pulse.read,fmul,fsub,wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,
    sub_eq_add_neg]

theorem vector_time (u : Axis V) (f : V → K) (x : Rope V K) (z : x.length ≤ u.len) :
    (vector u f x).time ≤ 50 + 200*u.len := by
  have a := dot_time f x
  have c := row_time u (π:=Pulse.fst) (fun _ => by change 2 ≤ 3;decide) x
  have d := row_time u (π:=Pulse.snd) (fun _ => by change 2 ≤ 3;decide) x
  have b := tab_le u (p:=coord (dot f x).val.1 (dot f x).val.2
    (row u Pulse.fst x).val (row u Pulse.snd x).val)
    (n:=19) (fun _ => le_rfl)
  simp only [vector,bind_time,Pulse.fst,Pulse.snd]
  norm_num at b
  omega

theorem vector_spec (u : Axis V) (f : V → K) {x : Rope V K} (v : Valid B s x) :
    Signal B s f (vector u f x).val ∧ Supp s (vector u f x).val := by
  rw [vector_val]
  by_cases n : s.Nonempty
  · have t := v.twin n
    exact ⟨t.rep f,seed t.left t.right f⟩
  rw [v.empty.mpr (not_nonempty_iff_eq_empty.mp n)]
  constructor
  · intro r
    have z : ¬ Polar.KernelTest B s f r := fun k => n (nonempty_of_test k)
    simp [z,wedge,one,two]
  intro i _
  simp [wedge,one,two]

end Strip

end
end FastLDMI.TS2
