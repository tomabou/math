import FastLDMI.Audit.CellOrigin.Buffer
import FastLDMI.Thaw.Main

/-!
# Why keeping the old matrix matters

A nonempty valid tape really does select a nonempty batch and a
nonempty square in its first sweep. A square scatter performs the outer
row write and an inner scalar write, even when all numerical corrections
happen to vanish.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Thaw Peel Shear Batched

namespace Trigger

def Active (v : Axis V) (r : List (Event V K)) (A : Matrix V V K) : Prop :=
  0 < v.len ∧ ∃ (o : Event V K) (xs : List (Item V K)),
    (Thaw.labels v (rev r []).val).val = tag o :: xs ∧
    let l := (sift (tag o) (tag o :: xs)).val.1
    let d := (dim (tag o).1).val
    let terms := (Thaw.extract v A l).val
    (collect v o.scope).val ≠ [] ∧ (chunks d terms).val ≠ []

variable [Fintype V] [DecidableEq K]

theorem active (v : Axis V) {s : Fin k → Event V K}
    (on : ∀ i, (s i).hub ∈ (s i).scope) (p : 0 < k) (n : k ≤ v.len) (A : Matrix V V K) :
    Active v (List.ofFn s) A := by
  have ht : (List.ofFn s).reverse ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp only [List.length_reverse,List.length_ofFn,List.length_nil] at h
    omega
  obtain ⟨o,u,e⟩ := List.exists_cons_of_ne_nil ht
  have ho : o ∈ List.ofFn s := List.mem_reverse.mp (by rw [e];exact List.mem_cons_self)
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
  let xs := u.map tag
  refine ⟨p.trans_le n,s i,xs,?_,?_⟩
  · rw [Thaw.labels_val,rev_val,List.append_nil,e,List.map_cons]
  have g := on i
  have f : 0 < (s i).scope.card := Finset.card_pos.mpr ⟨_,g⟩
  have b : big (s i) (s i) := ⟨g,by omega⟩
  let o := s i
  let l := (sift (tag o) (tag o::xs)).val.1
  let d := (dim (tag o).1).val
  have bl : 0 < l.length := by
    simp only [l,o,sift_cons,pick_val,if_pos b,List.length_cons]
    omega
  have bd : 0 < d := by unfold d;rw [dim_val];exact Nat.succ_pos _
  have c : (Thaw.extract v A l).val.length = 2*l.length := by
    rw [Thaw.extract_val,pending_count,List.length_reverse]
  constructor
  · intro z
    have y := Small.Code.len v (s i).scope
    unfold Small.Code.listing at y
    rw [z,List.length_nil] at y
    omega
  · intro z
    have y := (Batched.groups (Thaw.extract v A l).val bd).flat
    rw [z,List.flatten_nil] at y
    rw [← y,List.length_nil] at c
    omega

omit [Fintype V] [DecidableEq K] in
theorem writes (R J : Fin (m+1) → V) (M : MM.Mat K (m+1) (m+1)) (A : Matrix V V K) :
    let i := Fin.last m
    let B := (steps A (Parcel.send R J M) m (Nat.le_succ m)).val
    let y := (steps (B (J i)) (Parcel.write R M i) m (Nat.le_succ m)).val
    let z := (Pulse.put y (R i) (y (R i)+M i i)).val
    (Parcel.scatter R J M A).val = Matrix.of (Pulse.put B (J i) z).val := by
  let i := Fin.last m
  have h := steps_succ A (Parcel.send R J M) i
  let B := (steps A (Parcel.send R J M) m (Nat.le_succ m)).val
  have b := steps_succ (B (J i)) (Parcel.write R M i) i
  exact h.trans (congrArg (fun y => Matrix.of (Pulse.put B (J i) y).val) b)

theorem singleton {v : Axis V} {T : MM.Seed} {M β R : ℕ}
    {s : Fin 1 → Event V K} {P : Arbor.Input V K} {D : Finset V}
    (f : Scant.Setup T K v v M β R) (w : Unroll.Path P D s)
    (c : Peel.Bounded s (R*M)) (n : 1 ≤ v.len) (A : Matrix V V K) :
    let o := s 0
    (Thaw.restore T v (List.ofFn s) A).val = A ↔ ∀ i ∈ o.scope, ∀ j ∈ o.scope,
      A i o.hub * dir false o j + dir false o i * A o.hub j = 0 := by
  rw [(Thaw.restore_ok f w c n A).1]
  simp only [List.ofFn_succ,List.ofFn_zero,List.reverse_singleton,Thaw.lower,
    List.foldl_cons,List.foldl_nil]
  constructor
  · intro e i a j b
    have t := Thaw.on (s 0) A a b
    rw [e] at t
    exact (add_left_cancel (t.symm.trans (add_zero _).symm))
  · intro e
    ext i j
    by_cases h : i ∈ (s 0).scope ∧ j ∈ (s 0).scope
    · rw [Thaw.on _ _ h.1 h.2,e i h.1 j h.2,add_zero]
    exact Thaw.off _ _ h

end Trigger

end
end FastLDMI.Audit.CellOrigin
