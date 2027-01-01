import FastLDMI.Tier.Maximum.Run

/-! # Correctness, termination and cost of a full maximum call -/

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

def budget (γ N M : ℕ) := 7100000*γ*N^2*M

variable (b : Budget cfg.fast ε S T' C D cfg.both.len N cfg.threshold d γ)
include b

theorem absorb :
    64*(cfg.left.len+cfg.right.len+1) + charge γ N cfg.threshold ≤
      budget γ N cfg.threshold := by
  have s : cfg.both.len = cfg.left.len + (cfg.right.len + cfg.right.len) := by
    simp [Axis.length_eq,Axes]
  have u := b.size.large
  have m : 0 < cfg.threshold := by have := b.size.high; omega
  have g : N ≤ γ*N^2*cfg.threshold :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans
      ((Nat.le_mul_of_pos_left _ (pos b)).trans (Nat.le_mul_of_pos_right _ m))
  unfold charge budget
  simp only [Nat.mul_assoc] at g ⊢
  omega

theorem run_spec (h : Actual A α y f) (v : Numeric.Valid A' α Z y) (c : Clean f) :
    (run cfg α (display y f)).Ensures (Solved A α y f) (budget γ N cfg.threshold) := by
  obtain ⟨P,L,s,z⟩ := h.forest
  have t : (invokeMaximum cfg α y f).Ensures (Result cfg.threshold s)
      (charge γ N cfg.threshold) := execute_ok b cfg.left cfg.right s z c h.available
  refine ⟨?_,(run_time ..).trans ((Nat.add_le_add_left t.2 _).trans (absorb b))⟩
  rw [run_val]
  exact result h v s t.1

theorem ordinary (h : Actual A α y f) (v : Numeric.Valid A' α Z y) (c : Clean f)
    (p : loc.accepts f.tree) :
    let q := run cfg α (display y f)
    ∃ y', Mounted A α y' q.val ∧ y.Maximum y' ∧ Ordinary y' q.val.snap.tree ∧
      (∀ m, Normal m .empty All q.val.snap.tree) ∧ q.val.snap.saved.saved = y'.origin ∧
      Location f.tree q.val.snap.tree ∧ loc.accepts q.val.snap.tree ∧ Clean q.val.snap ∧
      Meter.Shift univ f.tree q.val.snap.tree 0 ∧ q.time ≤ budget γ N cfg.threshold := by
  obtain ⟨r,cost⟩ := run_spec b h v c
  obtain ⟨y',m,o⟩ := r.state
  obtain ⟨s,e,n⟩ := r.ordinary v m o
  exact ⟨_,m,o,s,n,e.symm,r.location,loc.keep r.location p,r.clean,r.shift,cost⟩

end
end FastLDMI.Tier.Maximum
