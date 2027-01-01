import FastLDMI.Tier.Maximum.Numerical

/-! # A call to the solver on raw memory -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Service Scaling Numeric Numeric.Dynamic Pulse Install Panel Tail

variable {A A' : Mat (Axes T I) K} {α : I → ℤ} {y y' : Face T I K}
    {f f' : Snapshot T I K} {w : Store (Axes T I) K} {q : Finset T}
    {X : Type} {Z : Numeric.Tree T X} {x x' : Memory T I K}
    {cfg : Solver T I K} {loc : Site T I K}
    {P : Tier.Book (Axes T I) K} {L : Polar.Change (Axes T I) K}

set_option synthInstance.maxSize 1000
variable [DecidableEq K]

def run (cfg : Solver T I K) (α : I → ℤ) (u : Memory T I K) := do
  let U ← ref u.active
  let p ← ref u.price
  let m ← ref u.marks
  let f ← ref u.snap
  let w ← Flux.weights cfg.right α m
  let a ← execute cfg.left cfg.right cfg.both cfg.pos cfg.fast cfg.threshold U p w f
  install cfg.left u a

def invokeMaximum (cfg : Solver T I K) (α : I → ℤ) (y : Face T I K)
    (f : Install.Snapshot T I K) :=
  execute cfg.left cfg.right cfg.both cfg.pos cfg.fast cfg.threshold y.chart.live y.chart.price (weight α y.marks) f

theorem run_val (cfg : Solver T I K) (α : I → ℤ) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (run cfg α (display y f)).val =
      Panel.next (display y f) (invokeMaximum cfg α y f).val.1 (invokeMaximum cfg α y f).val.2 := by
  have h := install_val cfg.left (display y f) (invokeMaximum cfg α y f).val
  unfold run
  rw [bind_val,bind_val,bind_val,bind_val,bind_val,bind_val]
  simp only [ref_val,display,Flux.weights_val]
  exact h

theorem run_time (cfg : Solver T I K) (α : I → ℤ) (y : Face T I K)
    (f : Install.Snapshot T I K) :
    (run cfg α (display y f)).time ≤
      64*(cfg.left.len+cfg.right.len+1) + (invokeMaximum cfg α y f).time := by
  have t := Flux.weights_time cfg.right α y.marks
  have h := install_time cfg.left (display y f) (invokeMaximum cfg α y f).val
  have add {x y n a b : ℕ} (z : x ≤ 4+b*25) (f : y ≤ 32*(a+1)) :
      2+(2+(2+(2+(x+1+(n+1+y)))) ) ≤ 64*(a+b+1)+n := by omega
  unfold run
  rw [bind_time,bind_time,bind_time,bind_time,bind_time,bind_time]
  simp only [ref_val,ref_time,display,Flux.weights_val]
  exact add t h


end
end FastLDMI.Tier.Maximum
