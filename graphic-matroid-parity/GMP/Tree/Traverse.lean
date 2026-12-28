import GMP.Tree.Step
import GMP.Tree.CheckMachine

/-!
# Termination of the preorder traversal

The direction scan and the root scan share a single instruction loop.
The fuel is `2*n + 4*m`, even for a disconnected input or an empty
selection. A completed traversal determines exactly the selected forest.
-/

namespace GMP.Tree

open Finset GMP.Cost GMP.Reduction.ArrayCode

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {S : Finset (Edge m)}
  {q : Inbox n m} {b : Links}

def traverse (n twice len fuel : ℕ) (b : Links) :=
  Cost.bind (alloc n (unseen n)) fun a =>
  Cost.bind (alloc len blank) fun z =>
  loop fuel (fun _ => Machine.step n twice) ((n,n,0),b,a,z)

abbrev Params := ℕ × ℕ × ℕ × ℕ

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedTraverse : Checked F (fun z : Params × Links =>
    traverse z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  have duplicate : Move F (fun z : ℕ × Params × Machine =>
      (z.2.1,z.2.1.1,z.2.1.2.1,z.2.2)) := by certify_cost
  have run := checkedLoop (F := F) (E := Params) (S := Machine)
    (body := fun _ p => Machine.step p.1 p.2.1) (n := fun z => z.2.2.2)
    (by certify_cost) (.input duplicate (.frame Machine.checkedStep))
  have mv : Move F (fun z : ((Params × Links) × Array Node) × Array Row =>
      (z.1.1.1,(z.1.1.1.1,z.1.1.1.1,0),z.1.1.2,z.1.2,z.2)) := by certify_cost
  have nodes : Checked F (fun z : Params × Links =>
      Cost.extend z z.1.1 (unseen z.1.1)) := by certify_cost
  have rows : Checked F (fun z : (Params × Links) × Array Node =>
      Cost.extend z z.1.1.2.2.1 blank) := by certify_cost
  exact .pipe nodes (.pipe rows (.input mv (.output run .snd)))

end Syntax

structure Finished (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (w : Stage n m)
    (z : Machine) : Prop where
  sound : Stage.Sound G S w
  all : ∀ x, w.t.Done x
  nil : w.t.stack = []
  exact : w.D = S
  stored : Stored w.t w.k z.nodes
  written : Written m w.t w.k z.rows

theorem traverse_spec (forest : G.Forest S) (offers : Inbox.Offers G S q)
    (size : q.size ≤ 4*m) (rep : Represents q (4*m) b) :
    let z := traverse n (2*m) (capacity n m) (2*n+4*m) b
    (∃ w, Finished G S w z.1) ∧ z.2 ≤ 14 + 54*n + 102*m := by
  let fuel := 2*n+4*m
  let P := fun i z => ∃ a, Trail.Valid G S a ∧ Encoded a z ∧ a.weight ≤ fuel-i
  have init : P 0 ((n,n,0),b,Array.replicate n (unseen n),
      Array.replicate (capacity n m) blank) := by
    refine ⟨Trail.init q,Trail.valid_init offers,Encoded.init rep,?_⟩
    rw [Trail.weight_init]
    unfold fuel
    omega
  have step (i) (_ : i < fuel) (z) (h : P i z) :
      P (i+1) (Machine.step n (2*m) z).1 ∧ (Machine.step n (2*m) z).2 ≤ 19 := by
    obtain ⟨a,good,enc,remain⟩ := h
    obtain ⟨⟨c,good',enc',less⟩,cost⟩ := Machine.step_spec good enc
    exact ⟨⟨c,good',enc',by omega⟩,cost⟩
  obtain ⟨⟨a,h,p,wt⟩,cost⟩ := loop_bound P init step
  obtain ⟨zero,nil⟩ := Trail.weight_zero (a := a) (by omega)
  have done := Trail.finished h zero nil
  refine ⟨⟨a.w,h.sound,done,nil,h.inbox.complete h.sound forest done,p.stored,p.written⟩,?_⟩
  simp only [traverse,Cost.bind,alloc]
  unfold capacity fuel at *
  omega

end GMP.Tree
