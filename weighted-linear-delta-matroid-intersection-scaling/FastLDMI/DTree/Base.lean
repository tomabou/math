import FastLDMI.DTree.Array
import FastLDMI.DTree.Heavy

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Initializing every child's reply -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}


def dummy (K : Type) [Field K] (z : Heads g) : Replies g K :=
  fun j => ⟨∅,Star.unitVec K (z j)⟩

def seedCell (K : Type) [Field K] (p : Layout g T R) (z : Heads g) (j : I) :
    Result (Answer (Part g j) K) :=
  let m := (p.rows j).fill false (fun _ => ⟨false,steps [.read,.write]⟩)
  let v := (p.rows j).fill 0 (fun i =>
    ⟨if i = z j then 1 else 0,steps [.read,.read,.read,.read,.jump,.write]⟩)
  ⟨⟨Blocking.Emit.bits m.value,v.value⟩,m.cost+v.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write]⟩

def seed (K : Type) [Field K] (u : Index I) (p : Layout g T R) (z : Heads g) :=
  u.typed (fun _ => (⟨∅,0⟩ : Answer _ K)) (seedCell K p z)

omit [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R] [Fintype I] in
theorem seed_cell (K : Type) [Field K] (p : Layout g T R) (z : Heads g) (j : I) :
    (seedCell K p z j).value = dummy K z j ∧
    (seedCell K p z j).cost ≤ 28+22*(p.rows j).len := by
  have t := (p.rows j).fill_spec (n:=2) false (fun _ => ⟨false,2⟩) _
    (fun _ => rfl) (fun _ => le_rfl)
  have s := (p.rows j).fill_spec (n:=6) (0:K) (fun i => ⟨if i = z j then 1 else 0,6⟩)
    (Star.unitVec K (z j)) (fun i => by simp [Star.unitVec,Pi.single_apply]) (fun _ => le_rfl)
  have m : Blocking.Emit.bits ((p.rows j).fill false (fun _ => ⟨false,2⟩)).value = ∅ :=
    by ext; simp [t.1]
  simp only [seedCell,dummy,steps,List.length_cons,List.length_nil]
  constructor
  · rw [m,s.1]
  have k := s.2
  have r := t.2
  norm_num at k r ⊢
  omega

omit [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R] in
theorem seed_ok (K : Type) [Field K] (u : Index I) (p : Layout g T R) (z : Heads g) :
    (seed K u p z).value = dummy K z ∧
    (seed K u p z).cost ≤ 9+41*u.len+22*Fintype.card V := by
  unfold seed
  obtain ⟨v,e⟩ := u.typed_ok (fun _ => (⟨∅,0⟩ : Answer _ K)) (seedCell K p z) _
    (fun i => (seed_cell K p z i).1)
  refine ⟨v,?_⟩
  rw [e]
  have q := sum_le_sum (s:=(univ : Finset I)) (fun i _ => (seed_cell K p z i).2)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,rows_len] at q
  rw [Index.length]
  omega

end Online

end
end FastLDMI.DTree
