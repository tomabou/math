import FastLDMI.Tier.Weak.Load

/-! # Restoring the original singleton prices and zeroing their contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


open Pulse

def restoreQ (v : Axis V) (t : Finset V) (q p : V → ℤ) :=
  tab v fun i => do
    let a ← bit t i
    test a (fun _ => Pulse.read q i) (fun _ => Pulse.read p i)

theorem restoreQ_val (v : Axis V) (σ : V → V) (q p : V → ℤ) :
    (restoreQ v (singles σ) q p).val = returnQ σ q p := by
  ext i; simp [restoreQ,tab_val,bit,test_val,Pulse.read,returnQ]

theorem restoreQ_time (v : Axis V) (t : Finset V) (q p : V → ℤ) :
    (restoreQ v t q p).time ≤ 4+v.len*13 := by
  apply tab_le v (n:=9)
  intro i; simp [test_time,bit,Pulse.read]

def restoreX (v : Axis V) (t : Finset V) (X : Matrix V V K) := fill v v fun i j => do
  let d ← equal v i j
  test d (fun _ => Pulse.cell X i j) fun _ => do
    let a ← bit t i
    let b ← bit t j
    test a (fun _ => ref 0) (fun _ => test b (fun _ => ref 0) (fun _ => Pulse.cell X i j))

theorem restoreX_val (v : Axis V) (σ : V → V) (X : Matrix V V K) :
    (restoreX v (singles σ) X).val = Sectional.diagonal (tag σ) X := by
  ext i j
  by_cases p : i = j
  · subst j; simp [restoreX,fill_val,test_val,equal,Sectional.diagonal]
  by_cases a : σ i = i <;> by_cases b : σ j = j <;>
    simp [restoreX,fill_val,test_val,equal,bit,Sectional.diagonal,tag,p,a,b]

theorem restoreX_time (v : Axis V) (t : Finset V) (X : Matrix V V K) :
    (restoreX v t X).time ≤ 6+v.len*(8+v.len*29) := by
  apply fill_time v v (n:=25)
  intro i j
  simp only [bind_time,bit,test_time,equal,ref_time,cell_time]
  split_ifs <;> decide

def unload (v : Axis V) (t : Finset V) (q : V → ℤ) (y : Store V K) := do
  let u ← ref y.q
  let B ← ref y.B
  let m ← ref y.m
  let x ← ref y.nodes
  let q' ← restoreQ v t q u
  let B' ← restoreX v t B
  let w ← ref (Bed.mk m q' B')
  ref (Store.mk w x)

theorem unload_val (v : Axis V) (σ : V → V) (x y : Store V K) :
    (unload v (singles σ) x.q y).val = restore σ x y := by
  simp only [unload,bind_val,ref_val,restoreQ_val,restoreX_val];rfl

theorem unload_time (v : Axis V) (t : Finset V) (q : V → ℤ) (y : Store V K) :
    (unload v t q y).time ≤ 23+v.len*13+v.len*(8+v.len*29) := by
  simp only [unload,bind_time,ref_time,ref_val]
  have a := restoreQ_time v t q y.q
  have d := restoreX_time v t y.B;omega

end
end FastLDMI.Tier.Weak
