import FastLDMI.DTree.Rapid.Spray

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

/-! # Writing a list of fresh coordinates by sparse row sweeps -/

omit [Fintype I] [DecidableEq I] in
theorem clip_mixed {A : LDMI.Mat V K} (a : Alt A) (s : Finset V) {i : V} (h : i ∈ s)
    [Fintype I] {q : I → V} (z : ∀ j, q j ∈ s) (u : I → K) :
    clip s (mixed i q u A) =
      mixed (⟨i,h⟩ : s) (fun j => ⟨q j,z j⟩) u (clip s A) := by
  let b : s := ⟨i,h⟩
  let f : I → s := fun j => ⟨q j,z j⟩
  have p := mixed_alt a i q u
  have v := mixed_alt (alt_clip s a) b f u
  have k (j : s) (e : j ≠ b) : mixed i q u A j.val i = mixed b f u (clip s A) j b := by
    rw [mixed_cross a _ _ _ (show j.val ≠ i from fun h => e (Subtype.ext h)),
      mixed_cross (alt_clip s a) _ _ _ e]
    rfl
  funext x y
  change mixed i q u A x.val y.val = mixed b f u (clip s A) x y
  by_cases t : y = b
  · subst y
    by_cases t : x = b
    · subst x; rw [p.diag,v.diag]
    exact k x t
  by_cases w : x = b
  · subst x; rw [p.skew,v.skew]; exact congrArg Neg.neg (k _ t)
  rw [mixed_out _ _ _ _ (show y.val ≠ i from fun h => t (Subtype.ext h))
      (show x.val ≠ i from fun h => w (Subtype.ext h)),mixed_out _ _ _ _ t w]
  rfl

variable {s : Finset (Slots T I R)}

def smear (p : Online.Layout g T R) (v : Index s) (r : Replies g K) :
    (l : List I) → sites p l ⊆ s → LDMI.Mat s K → Result (LDMI.Mat s K)
  | [],_,A => ⟨A,steps [.read,.jump,.read,.write]⟩
  | j::l,h,A =>
    have u := sites_at p (show j ∈ j::l from List.mem_cons_self)
    let x := (⟨fresh T R j,h u.2.1⟩ : s)
    let f : Part g j → s := fun i => ⟨coordinates T I (p.lookup j) i,h (u.2.2 i)⟩
    let a := Batch.dense v (p.rows j) x f (r j).ray A
    let b := smear p v r l ((sites_tail _ _ _).trans h) a.value
    ⟨b.value,a.cost+b.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

theorem smear_ok (p : Online.Layout g T R) (v : Index s) (r : Replies g K)
    (l : List I) (h : sites p l ⊆ s) (a : Alt Z) :
    (smear p v r l h (clip s Z)).value = clip s (spray p r l Z) ∧
    (smear p v r l h (clip s Z)).cost ≤ 4+80*mass g l*(v.len+1) := by
  induction l generalizing Z with
  | nil => simp [smear,spray,mass,steps]
  | cons j l ih =>
    have u := sites_at p (show j ∈ j::l from List.mem_cons_self)
    let x := (⟨fresh T R j,h u.2.1⟩ : s)
    let f : Part g j → s := fun i => ⟨coordinates T I (p.lookup j) i,h (u.2.2 i)⟩
    obtain ⟨e,t⟩ := Batch.dense_spec (alt_clip s a) v (p.rows j) x f (r j).ray
    have m := clip_mixed a s (h u.2.1) (fun i => h (u.2.2 i)) (r j).ray
    have d : sites p l ⊆ s := (sites_tail p j l).trans h
    obtain ⟨y,b⟩ := ih d (mixed_alt a (fresh T R j) (coordinates T I (p.lookup j)) (r j).ray)
    rw [smear,spray]
    dsimp only
    rw [e.trans m.symm]
    refine ⟨y,?_⟩
    rw [Index.length] at t
    refine (Nat.add_le_add_right (Nat.add_le_add t b) 30).trans ?_
    rw [show mass g (j::l) = 2+Fintype.card (Part g j)+mass g l from rfl]
    nlinarith [Nat.zero_le (Fintype.card (Part g j)*v.len)]

end Rapid

end
end FastLDMI.DTree
