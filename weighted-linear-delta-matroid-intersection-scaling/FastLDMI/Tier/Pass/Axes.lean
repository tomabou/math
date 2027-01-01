import FastLDMI.Tier.Pass.Three
import FastLDMI.Tier.Trial.Action

/-! # Commuting edits on disjoint scopes -/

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

omit [DecidableEq I] [Fintype I] in
theorem separate_swap (s : Separate C D) : Separate D C :=
  fun i q p => s i p q

theorem disjoint_product (s : Separate C D) (a : Supported C L) (b : Supported D M) :
    L * M = 0 := by
  ext i j
  rw [Matrix.mul_apply,zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases e : L i l = 0
  · rw [e,zero_mul]
  by_cases d : M l j = 0
  · rw [d,mul_zero]
  exact (s l (a i l e).2 (b l j d).1).elim

omit [Fintype I] in
theorem subtract_one (a : Confined C M) : Supported C (M-1) :=
  fun i j d => a i j (sub_ne_zero.mp d)

omit [Fintype I] in
theorem transpose_confined (a : Confined C M) : Confined C Mᵀ :=
  fun i j d => (a j i (by simpa [one_apply,eq_comm] using d)).symm

theorem fixed (s : Separate C D) (a : Confined C L) (b : Supported D M) :
    Lᵀ * M * L = M := by
  have v := disjoint_product s (subtract_one (transpose_confined a)) b
  have w := disjoint_product (separate_swap s) b (subtract_one a)
  rw [Matrix.sub_mul,one_mul,sub_eq_zero] at v
  rw [Matrix.mul_sub,mul_one,sub_eq_zero] at w
  rw [v,w]

theorem changes (s : Separate C D) (a : Confined C L) (b : Confined D M) :
    L * M = M * L := by
  have v := disjoint_product s (subtract_one a) (subtract_one b)
  have w := disjoint_product (separate_swap s) (subtract_one b) (subtract_one a)
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one] at v w
  rw [sub_eq_zero, sub_eq_iff_eq_add] at v w
  rw [v,w]
  abel

theorem commute (a : Acts C f) (b : Acts D g) (s : Separate C D) :
    Function.Commute f g := by
  induction a with
  | thenDo _ _ h k =>
    intro X
    dsimp
    rw [h X,k _]
  | @add L h =>
    induction b with
    | @add M k => exact fun X => add_right_comm X M L
    | @change M k =>
      intro X
      dsimp
      rw [Matrix.mul_add,Matrix.add_mul,fixed (separate_swap s) k h]
    | thenDo _ _ l m =>
      intro X
      exact (m _).trans (congrArg _ (l X))
  | @change L h =>
    induction b with
    | @add M k =>
      intro X
      dsimp
      rw [Matrix.mul_add,Matrix.add_mul,fixed s h k]
    | @change M k =>
      have u := changes s (transpose_confined h) (transpose_confined k)
      intro X
      dsimp
      simp only [Matrix.mul_assoc]
      rw [changes s h k,← Matrix.mul_assoc,u]
      simp only [Matrix.mul_assoc]
    | thenDo _ _ l m =>
      intro X
      exact (m _).trans (congrArg _ (l X))

end
end
end FastLDMI.Tier.Pass
