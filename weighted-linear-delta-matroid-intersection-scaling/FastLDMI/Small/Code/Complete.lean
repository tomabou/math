import FastLDMI.Small.Code.Replay

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable [DecidableEq K]

def first (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) (h : V) (g : V → K) :=
  slab v v C C fun i j => do
    let a ← equal v i h
    test a (fun _ => read g j) fun _ => atRotation v m S i j

theorem first_val (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K)
    (h : V) (g : V → K) (y : h ∈ C) :
    (first v C m S h (trial C m S g)).val = initial C m S h g := by
  ext i j
  rw [first,slab_val,initial,Matrix.updateRow_apply,cut,Matrix.of_apply]
  simp only [bind_val,equal,test_val,Pulse.read,decide_eq_true_eq,atRotation_val]
  by_cases e : i = h
  · subst i
    by_cases p : j ∈ C
    · simp [y,p]
    simp [y,p,trial_zero C m S g j p]
  simp [e]

theorem first_le (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) (h : V)
    (g : V → K) : (first v C m S h g).time ≤ 240*extent v C := by
  apply square_time (n:=40)
  intro i _ j _
  simp only [bind_time,test_time,equal,Pulse.read]
  have := atRotation_le v m S i j
  split <;> omega

def write (v : Axis V) (S : V → Answer V K) (x : Store V K) (y : Leap.Report V K)
    (A : Matrix V V K) := do
  let n ← tab v fun i => do
    let t ← read S i
    ref t.story
  let a ← ref x
  let b ← ref y.log
  let w ← ref (Story.patch n a b)
  let z ← ref y.store
  let R ← ref A
  ref (Answer.mk z R w)

theorem write_time (v : Axis V) (S : V → Answer V K) (x : Store V K) (y : Leap.Report V K)
    (A : Matrix V V K) : (write v S x y A).time ≤ 20*(v.len+1) := by
  have := tab_le v (n:=5) (p:=fun i => do let t ← read S i; ref t.story) (fun _ => le_rfl)
  simp only [write,bind_time,ref_time]; omega

def reflect (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K)
    (h : V) (g : V → K) (x : Store V K) (y : Leap.Report V K) := do
  let A ← first v C m S h g
  let l ← ref y.log
  let B ← trace v C A l
  write v S x y B

theorem reflect_val (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (h : V) (f : V → K) (y : Leap.Report V K) (e : h ∈ C) :
    (reflect v C x.m S h (trial C x.m S f) (start C x S) y).val =
      complete C x S h f y := by
  simp only [reflect,bind_val,ref_val,first_val _ _ _ _ _ _ e,trace_val]
  rfl

theorem reflect_le (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K)
    (h : V) (f : V → K) (x : Store V K) (y : Leap.Report V K) :
    (reflect v C m S h f x y).time ≤ 500*extent v C*(y.log.length+1) := by
  simp only [reflect,bind_time,ref_time,ref_val]
  have a := first_le v C m S h f
  have b := trace_le v C (first v C m S h f).val y.log
  have c := write_time v S x y (trace v C (first v C m S h f).val y.log).val
  unfold extent at *; nlinarith


end
end FastLDMI.Small.Code
