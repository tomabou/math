import FastLDMI.DTree.Rapid.Fork

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Deterministic light-child scan by a balanced recursion -/

def divide (p : Online.Layout g T R) (g₀ : Kernels) (ask : Children g K) :
    ℕ → Solver g T R K
  | 0,_,_,r => ⟨r,steps [.read,.jump,.read,.write]⟩
  | _+1,[],_,r => ⟨r,steps [.read,.jump,.read,.jump,.read,.write]⟩
  | _+1,[j],W,r => relay p j ask W r
  | n+1,i::j::l,W,r => fork p g₀ (divide p g₀ ask n) (i::j::l) W r

omit [DecidableEq K] in
theorem served_nil (p : Online.Layout g T R) (post : Post g K) (fee : Fee g K)
    (r : Replies g K) (q : 1 ≤ U)
    (x : Slots.Valid a E F B d w c (signals r) Z) (y : n ≤ 2000) :
    Served p a E F B d w post fee [] r c Z U ⟨r,n⟩ := by
  refine ⟨_,_,Pass.nil p r post x,?_⟩
  rw [List.toFinset_nil,sum_empty,add_zero]
  exact units q (y.trans tax_pos)

theorem divide_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (t : Alt E) (b : Alt B) (n : ℕ) :
    Works p a E F B d post fee ask n U (divide p g₀ ask n) := by
  induction n with
  | zero =>
    intro w c Z l W r len nd x e q
    have k := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst l
    rw [divide]
    exact served_nil p post fee r sc.large x (by decide)
  | succ n ih =>
    intro w c Z l W r len nd x e q
    match l with
    | [] =>
      rw [divide]
      exact served_nil p post fee r sc.large x (by decide)
    | [j] =>
      rw [divide]
      obtain ⟨u,Y,o,l⟩ := relay_ok t b x e q
      exact ⟨u,Y,o,l.trans (add_le_add (units sc.large (tax_single p j)) le_rfl)⟩
    | i::j::xs =>
      rw [divide]
      exact fork_ok h sc ih (by simp) len nd x e q

end Rapid

end
end FastLDMI.DTree
