import FastLDMI.Tier.Install.Label
import FastLDMI.Tier.Install.Hub

/-! # Installing the two shared grids and the index arrays -/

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


def entry (e : V ≃ Fin m) (G : Sq K m) (b : Bool) (i j : V) : Pulse K := do
  let h ← read e i
  let l ← read e j
  let u ← Pulse.cell G h l
  test b (fun _ => fneg u) (fun _ => ref u)

def grid (r : Axis V) (e : V ≃ Fin m) (G : Sq K m) (b : Bool) :=
  Pulse.fill r r (entry e G b)

omit [DecidableEq V] [Fintype V] in
theorem grid_val (r : Axis V) (e : V ≃ Fin m) (G : Sq K m) (b : Bool) :
    (grid r e G b).val = (if b then -G else G).submatrix e e := by
  ext; cases b <;> simp [grid,entry,fill_val,Pulse.read,fneg,test_val]

omit [DecidableEq V] [Fintype V] in
theorem grid_time (r : Axis V) (e : V ≃ Fin m) (G : Sq K m) (b : Bool) :
    (grid r e G b).time ≤ 48*(r.len+1)^2 := by
  apply (fill_time r r (p:=entry e G b) (n:=24) ?_).trans (by nlinarith)
  intro i j
  cases b <;> simp [entry,Pulse.read,test_time,fneg]

def marks (r : Axis V) (m θ : V → V) := tab r fun i => do
  let j ← read m i
  read θ j

def tick (r : Axis V) (q : V → ℤ) (D : Finset V) :=
  tab r fun i => do
    let t ← bit D i
    let a ← read q i
    test t (fun _ => intNeg a) (fun _ => ref a)

omit [DecidableEq V] [Fintype V] in
theorem marks_val (r : Axis V) (m θ : V → V) : (marks r m θ).val = θ ∘ m := rfl

omit [DecidableEq V] [Fintype V] in
theorem marks_time (r : Axis V) (m θ : V → V) :
    (marks r m θ).time ≤ 4+r.len*11 :=
  tab_le r (n:=7) fun _ => le_rfl

omit [Fintype V] in
theorem tick_val (r : Axis V) (q : V → ℤ) (D : Finset V) :
    (tick r q D).val = flipPrice q D := by
  ext i; simp [tick,tab_val,flipPrice,Pulse.bit,Pulse.read,test_val,intNeg]

omit [Fintype V] in
theorem tick_time (r : Axis V) (q : V → ℤ) (D : Finset V) :
    (tick r q D).time ≤ 4+r.len*20 := by
  apply tab_le r (n:=16)
  intro i
  simp only [bind_time,Pulse.bit,Pulse.read,test_time,ref_time,intNeg]
  split <;> decide


end
end FastLDMI.Tier.Install
