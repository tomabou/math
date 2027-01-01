import FastLDMI.DTree.Rapid.Remake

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

/-! # Passing the left half's pivot to the right half

The large slot array is scanned once to locate the coordinates.
A smaller square array suffices for both halves together.
-/

omit [DecidableEq V] [Fintype I] in
theorem mass_append (g : V → I) (l₁ l₂ : List I) :
    mass g (l₁++l₂) = mass g l₁ + mass g l₂ := by simp [mass]

omit [DecidableEq V] [Fintype I] in
theorem length_le_mass (g : V → I) (l : List I) : 2*l.length ≤ mass g l := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.length_cons,show mass g (j::l) = 2+Fintype.card (Part g j)+mass g l from rfl]
    omega

def cache {s : Finset V} (t : Finset V) (e : t = s) (A : LDMI.Mat s K) : Window V K :=
  Window.partialAt t (e.symm ▸ A)

omit [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] in
theorem cache_is {s : Finset V} (t : Finset V) (e : t = s) (A : LDMI.Mat s K) :
    cache t e A = Window.partialAt s A := by cases e;rfl

def cross (p : Online.Layout g T R) (g₀ : Kernels) (l l₁ : List I)
    (z : sites p l₁ ⊆ sites p l) (W : Window (Slots T I R) K) (r : Replies g K) :
    Result (Window (Slots T I R) K) :=
  let a := locate p l
  let b := remake p g₀ a.value.1 l₁ z W r
  ⟨cache a.value.2 (locate_is p l) b.value,a.cost+b.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.read,.read,.read,.write,.write]⟩

def crossFee (n m : ℕ) := 1000*((n+1)+(m+1)^2)

private theorem cross_cost {x y j : ℕ} (p : 1 ≤ U)
    (a : x ≤ 34+21*n+27*m)
    (b : (y:ℝ) ≤ U*(redo n j k:ℝ)) (c : j ≤ m) (e : k ≤ m) :
    ((x+y+20:ℕ):ℝ) ≤ U*(crossFee n m:ℝ) := by
  have l : 34+21*n+27*m+20 + redo n j k ≤ crossFee n m := by
    unfold crossFee redo
    have i := Nat.pow_le_pow_left (Nat.succ_le_succ c) 2
    have o := Nat.pow_le_pow_left (Nat.succ_le_succ e) 2
    linarith only [i,o,Nat.zero_le n,Nat.zero_le m,Nat.zero_le (m^2)]
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr l) (zero_le_one.trans p)
  rw [Nat.cast_add,mul_add] at v
  have u := (add_le_add (units p (Nat.add_le_add_right a 20)) b).trans v
  rw [← Nat.cast_add] at u
  convert u using 2
  omega

theorem cross_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (z : sites p l₁ ⊆ sites p l) (nd : l.Nodup) (o : mass g l₁ ≤ mass g l)
    (e : W.Agrees (sites p l) Z)
    (a : Alt Z) (b : Alt Z₁) (u : Pivot (spray p r l₁ Z) (swaps T R l₁) Z₁) :
    (cross p g₀ l l₁ z W r).value.Agrees (sites p l) Z₁ ∧
      ((cross p g₀ l l₁ z W r).cost:ℝ) ≤ U*(crossFee p.slots.len (mass g l):ℝ) := by
  obtain ⟨x,t⟩ := remake_ok h sc (locate p l).value.1 z e a b u
  dsimp only [cross]
  rw [x,cache_is]
  refine ⟨Window.accepted _ _,cross_cost sc.large (locate_ok p l) t o ?_⟩
  rw [Index.length,Fintype.card_coe]
  exact sites_le p l nd

end Rapid

end
end FastLDMI.DTree
