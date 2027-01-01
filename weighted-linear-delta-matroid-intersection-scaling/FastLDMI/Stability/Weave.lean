import FastLDMI.Stability.Project
import FastLDMI.Stability.Extend

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

variable {q : V → ℤ} {t : ℤ} {D : Changes g K} {T : Table.Tables g K} {c : V → Bool}

theorem project_join (s : ∀ i, (T i).Safe) (c : V → Bool) :
    project (Table.join g T) c =
    weave g (fun i => project (T i) (atV g i c)) := by
  have e : flag c = weave g (K := K) (fun i => flag (atV g i c)) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    apply eqH g
    intro k
    rw [weave_mv]
    funext i
    change (flag c *ᵥ _) (here g k i) = _
    rw [flag_apply,flag_apply]
    cases i <;> rfl
  simp only [project,Table.join,carry,e,weave_inv g (fun i => (s i).iso.unit),weave_mul]

theorem weave_fits (x : ∀ i, Fits (atV g i q) t (D i)) : Fits q t (weave g D) := by
  intro i j n
  induction i using allH g with
  | h k i =>
    induction j using allH g with
    | h l j =>
      by_cases d : l = k
      · subst l; rw [weave_at] at n
        have a : price (atV g k q) i ≤ price (atV g k q) j + t := x k n
        rw [← at_price] at a; exact a
      exact (n (weave_off g _ d _ _)).elim

theorem weave_front (q : V → ℤ) (t : ℤ) (D : Changes g K) :
    front q t (weave g D) =
      weave g (fun i => front (atV g i q) t (D i)) := by
  ext x y
  induction x using allH g with
  | h i x =>
    induction y using allH g with
    | h j y =>
      rw [front,lead_apply]
      by_cases d : j = i
      · subst j; rw [weave_at,weave_at,front,lead_apply,← at_price]; rfl
      rw [weave_off g _ d,weave_off g _ d]; simp

def edges (T : Table.Tables g K) (c : V → Bool) (t : ℤ) : Changes g K :=
  fun i => front (T i).q t (project (T i) (atV g i c))

theorem order_join (s : ∀ i, (T i).Safe)
    (f : ∀ i, Fits (T i).q t (project (T i) (atV g i c))) :
    Fits (Table.join g T).q t (project (Table.join g T) c) ∧
    front (Table.join g T).q t (project (Table.join g T) c) = weave g (edges T c t) := by
  rw [project_join s,weave_front]
  refine ⟨weave_fits fun i => ?_,?_⟩
  · rw [Table.join_q]; exact f i
  · simp only [Table.join_q]; rfl

theorem adj_plain (b : Bool) :
    Adj (if b then (1 : Change V K) else 0) := by
  intro x y
  split
  · rw [one_mulVec,one_mulVec,polar_eq (∅ : Finset V),polar_eq (∅ : Finset V),add_comm]
  · rw [zero_mulVec,zero_mulVec,polar0,polar0]

end
end FastLDMI.Stability
