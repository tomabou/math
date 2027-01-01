import FastLDMI.Tier.Pass.Axes

/-! # Transport of principal pivots outside an edit -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}

open Trial
section
variable {I : Type} [DecidableEq I] [Fintype I] {C D : I → Prop}
  {R S U M L : Matrix I I K} {E : Finset I}
  {f g : Matrix I I K → Matrix I I K}

theorem restricted (a : Supported C M) (s : Separate (· ∈ E) C)
    (x : I → K) {i : I} (p : i ∈ E) : (M *ᵥ x) i = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp
  have q : M i j = 0 := by by_contra u; exact s i p (a i j u).1
  rw [q,zero_mul]

theorem restricted' (a : Supported C M) (s : Separate (· ∈ E) C)
    (x y : I → K) : M *ᵥ swapOn E x y = M *ᵥ x := by
  ext i
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp
  by_cases p : M i j = 0
  · rw [p,zero_mul,zero_mul]
  rw [swapOn,if_neg (fun q => s j q (a i j p).2)]

theorem restricted_add (a : Supported C M) (s : Separate (· ∈ E) C)
    (x y z : I → K) : swapOn E (x + M *ᵥ z) y = swapOn E x y + M *ᵥ z := by
  ext i
  by_cases p : i ∈ E <;> simp [swapOn,p,restricted a s z]

theorem add_before (a : Supported C M) (s : Separate (· ∈ E) C)
    (x y z : I → K) : swapOn E x (y + M *ᵥ z) = swapOn E x y := by
  ext i
  by_cases p : i ∈ E <;> simp [swapOn,p,restricted a s z]

theorem change_after (a : Confined C M) (s : Separate (· ∈ E) C)
    (x y : I → K) : M *ᵥ swapOn E x y = swapOn E (M *ᵥ x) y := by
  have h (z : I → K) : M *ᵥ z = z + (M-1) *ᵥ z := by
    rw [sub_mulVec,one_mulVec,add_sub_cancel]
  rw [h,restricted' (subtract_one a) s,h x,restricted_add (subtract_one a) s]

theorem change_before (a : Confined C M) (s : Separate (· ∈ E) C)
    (x y : I → K) : swapOn E x (M *ᵥ y) = swapOn E x y := by
  have h : M *ᵥ y = y + (M-1) *ᵥ y := by rw [sub_mulVec,one_mulVec,add_sub_cancel]
  rw [h,add_before (subtract_one a) s]

theorem forward (a : Acts C f) (s : Separate (· ∈ E) C) (p : Pivot R E S) :
    Pivot (f R) E (f S) := by
  induction a generalizing R S with
  | thenDo _ _ h k => exact k (h p)
  | @add M h =>
    intro x
    change (S+M) *ᵥ swapOn E x ((R+M) *ᵥ x) = swapOn E ((R+M) *ᵥ x) x
    rw [add_mulVec,add_mulVec,add_before h s,restricted_add h s,restricted' h s]
    exact congrArg (· + M *ᵥ x) (p x)
  | @change M h =>
    intro x
    change (Mᵀ*S*M) *ᵥ swapOn E x ((Mᵀ*R*M) *ᵥ x) =
      swapOn E ((Mᵀ*R*M) *ᵥ x) x
    simp only [← mulVec_mulVec]
    rw [change_before (transpose_confined h) s,change_after h s,←
      change_after (transpose_confined h) s,← change_before h s (R *ᵥ M *ᵥ x) x]
    exact congrArg (Mᵀ *ᵥ ·) (p (M *ᵥ x))

theorem preserve_reg (a : Acts C f) (s : Separate (· ∈ E) C) (R : Matrix I I K) :
    Reg (f R) E ↔ Reg R E :=
  reg_congr fun i hi j hj => a.away s (fun _ _ _ _ => rfl) i j hi hj

end
end
end FastLDMI.Tier.Pass
