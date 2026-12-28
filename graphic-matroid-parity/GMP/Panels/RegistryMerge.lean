import GMP.Panels.RegistrySwap
import GMP.Panels.RegistryTransfer
import GMP.Panels.Interface

/-!
# Retiring an arbitrary logical label

The comparison concerns historical sizes. The numerical service sees
the change in physical names even when it is the logical survivor whose
rows physically move.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors

variable {S : Type} (p : Listener S)

def direct (z : State S × Direction) : Run (State S) :=
  let r := frame (transfer p) (z.1.1.1,(z.1.1.2,z.1.2),z.2)
  (((r.1.1,r.1.2.1),r.1.2.2),r.2)

def reverse (z : State S × Direction × Direction) : Run (State S) :=
  Cost.bind (frame exchange ((z.2.2,z.1.1.2,z.1.2),z.1.1.1,z.2)) fun t =>
  direct p (((t.2,t.1.2.1),t.1.2.2),t.1.1.2,t.1.1.1)

def merge (z : State S × Dispatch.Join) : Run (State S) :=
  let i := z.2.2.2
  let j := z.2.2.1
  Cost.bind (read z.1.1.1.1 i 0) fun x =>
  Cost.bind (read z.1.1.1.1 j 0) fun y =>
  Cost.bind (read z.1.1.2.2 x (0,0)) fun l =>
  Cost.bind (read z.1.1.2.2 y (0,0)) fun r =>
  branch (le r.2 l.2)
    (fun _ => direct p (z.1,x,y))
    (fun _ => reverse p (z.1,(i,j),x,y))

theorem direct_checked (h : Checked Bit p) : Checked Bit (direct p) := by
  certify_cost [Checked.frame (W := Palette) (transfer_checked p h)]

theorem reverse_checked (h : Checked Bit p) : Checked Bit (reverse p) := by
  certify_cost [Checked.frame (W := Direction × Store × S) exchange_checked,direct_checked p h]

theorem merge_checked (h : Checked Bit p) : Checked Bit (merge p) := by
  certify_cost [direct_checked p h,reverse_checked p h]

variable {p} {n k c : ℕ} {u : Front (Fin n)} {φ : Equiv.Perm (Fin n)}
  {i j : Fin n} {R : Model S} {s : State S}

theorem Registration.get (h : Registration R u φ s k) (i : Fin n) :
    (read s.1.1.1 i.val 0).1 = (φ i).val := by
  simp only [Cost.read,h.index.label i,Option.getD_some]

theorem Registration.size (h : Registration R u φ s k) (i : Fin n) :
    (read s.1.2.2 (φ (u.tint i)).val (0,0)).1.2 = u.width i :=
  (h.lists.size i).trans (phys_width φ u i)

theorem Registration.merge_eq (h : Registration R u φ s k) (p : Listener S)
    (depth : ℕ) (i j : Fin n) :
    let x := (φ (u.tint i)).val
    let y := (φ (u.tint j)).val
    let z := if u.width j ≤ u.width i then direct p (s,x,y) else
      reverse p (s,((u.tint i).val,(u.tint j).val),x,y)
    merge p (s,depth,(u.tint j).val,(u.tint i).val) = (z.1,z.2+10) := by
  simp only [merge,Cost.bind,branch,h.get,h.size,le,decide_eq_true_eq]
  split <;> simp only [Prod.mk.injEq,true_and]
    <;> simp only [Cost.read] <;> omega

theorem Registration.merge (h : Registration R u φ s k)
    (funded : Funded p (Legal n) R c) (ne : u.tint i ≠ u.tint j) (depth : ℕ) :
    let z := Registry.merge p (s,depth,(u.tint j).val,(u.tint i).val)
    ∃ ψ k', Registration R (u.join i j) ψ z.1 k' ∧
      z.2 + allowance c (u.join i j) k' ≤ allowance c u k + (c+80) := by
  have diff : (physical φ u).tint i ≠ (physical φ u).tint j := φ.injective.ne ne
  rw [h.merge_eq p depth i j]
  split
  · rename_i small
    have le : (physical φ u).width j ≤ (physical φ u).width i := by
      rwa [phys_width,phys_width]
    obtain ⟨lists,k',active,pay⟩ := transfer_paid funded h.lists h.active diff le
    rw [phys_join] at lists active pay
    refine ⟨φ,k',⟨h.index,lists,active⟩,?_⟩
    simp only [allowance,phys_relabel] at pay ⊢
    simp only [physical,direct,frame] at pay ⊢
    omega
  · rename_i large
    have le : (physical φ u).width i ≤ (physical φ u).width j := by
      rw [phys_width,phys_width]
      omega
    obtain ⟨lists,k',active,pay⟩ := transfer_paid funded h.lists h.active diff.symm le
    rw [phys_other] at lists active pay
    refine ⟨flip φ (u.tint i) (u.tint j),k',⟨h.index.swap _ _,lists,active⟩,?_⟩
    simp only [allowance,phys_relabel] at pay ⊢
    simp only [physical,reverse,Cost.bind,frame,exchange_eq,direct]
      at pay ⊢
    omega

end GMP.Panels.Registry
