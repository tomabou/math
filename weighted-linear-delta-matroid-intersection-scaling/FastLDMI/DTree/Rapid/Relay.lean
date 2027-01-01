import FastLDMI.DTree.Rapid.Window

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

/-! # A leaf of the bisection tree

This step only writes the new reply. Its two-point pivot is a theorem
used by the parent, so this pivot is never evaluated at a leaf.
-/

variable {W : Window (Slots T I R) K}

def relay (p : Online.Layout g T R) (j : I) (ask : Children g K)
    (W : Window (Slots T I R) K) (r : Replies g K) : Result (Replies g K) :=
  let x := request p j W
  let y := ask j x.value
  ⟨Function.update r j y.value,x.cost+y.cost+steps [
    .read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.write,.write]⟩

theorem relay_ok (t : Alt E) (b : Alt B) (v : Slots.Valid a E F B d w c (signals r) Z)
    (e : W.Agrees (sites p [j]) Z) (s : Needs p d w c post fee ask r [j]) :
    let z := relay p j ask W r
    ∃ c₁ Z₁, Pass p a E F B d w post [j] r c Z z.value c₁ Z₁ ∧
      (z.cost:ℝ) ≤ ((30+39*(p.rows j).len:ℕ):ℝ) + ∑ i ∈ [j].toFinset, fee i (z.value i) := by
  let x := request p j W
  let y := ask j x.value
  let u := (relay p j ask W r).value
  have j₀ : u j = y.value := Function.update_self ..
  obtain ⟨q,k,n,g⟩ := s j (by simp)
  obtain ⟨l,h⟩ := request_ok e
  have m : x.value ≠ 0 := l.symm ▸ v.nonzero q t b k n
  have m₀ : x.value ⬝ᵥ (r j).ray ≠ 0 := by
    rw [show x.value = _ from l]
    apply (v.accept q t b k n (signals r j)).mpr
    rw [Function.update_eq_self]
    exact v.ready
  obtain ⟨z,d₁,r₁⟩ := g _ m m₀
  have c₀ : trial (p.lookup j) Z ⬝ᵥ y.value.ray ≠ 0 := by
    rw [← l]; exact d₁
  let c₁ := Slots.set c j y.value.ray
  let O := mixed (fresh T R j) (coordinates T I (p.lookup j)) y.value.ray Z
  let Z₁ := LDMI.pivot O (old T R j) (fresh T R j)
  refine ⟨c₁,Z₁,⟨?_,?_,fun _ u => u.set _,?_,?_⟩,?_⟩
  · intro i o
    have e := List.mem_singleton.mp o
    subst i
    rw [show (relay p j ask W r).value j = _ from j₀]
    exact z
  · intro i o
    exact Function.update_of_ne (show i ≠ j by simpa using o) _ _
  · change Slots.Valid _ _ _ _ _ _ _ (signals (Function.update r j y.value)) _
    rw [signals_set,List.toFinset_cons,List.toFinset_nil,insert_union,empty_union]
    exact v.next q t b k n c₀
  · rw [spray,spray,show (relay p j ask W r).value j = _ from j₀]
    have p₀ : swaps T R [j] = twins T R j := by simp [swaps]
    rw [p₀]
    exact pivot_correct (mixed_alt v.alt _ _ _) ((edge v.alt _ _).mpr c₀)
  rw [show [j].toFinset = {j} by simp,sum_singleton]
  change ((x.cost+y.cost+22:ℕ):ℝ) ≤ _ + fee j (u j)
  rw [j₀,add_right_comm,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr (by change x.cost ≤ _ at h; omega)) r₁

end Rapid

end
end FastLDMI.DTree
