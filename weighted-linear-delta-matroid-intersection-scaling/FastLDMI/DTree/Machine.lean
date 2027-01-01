import FastLDMI.DTree.Node

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open MM Arms.Dag

/-! # The common one-node interface -/

abbrev Processor (K : Type) :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] {g : V → I},
    Index V → Index I → Heads g → Matrix Bool Bool K → Matrix Bool V K → Matrix V V K →
      Finset I → V → Children g K → Result (Answer V K)

open Online
variable {M N : ℕ} {U : ℝ}

structure Engine (K : Type) [Field K] (p : Processor K) (N M : ℕ) (U : ℝ) : Prop where
  large : 1 ≤ U
  exec : ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    {g : V → I} {a : Heads g} {E : Matrix Bool Bool K} {F : Matrix Bool V K}
    {B : Matrix V V K} {w : Finset I} {post : Post g K} {fee : Fee g K}
    {ask : Children g K} (_ : Fintype.card V ≤ N) (v : Index V) (u : Index I) (h : V)
    (_ : Alt E) (_ : Alt B) (_ : ∃ z, IsUnit (table a (atoms K z) E F B).det)
    (hold : Prop) (_ : hold → IsUnit (table a (atoms K a) E F B).det)
    (_ : ∀ i (r : Part g i → K), r ≠ 0 → (hold → r (a i) ≠ 0) →
      let z := ask i r
      post i z.value ∧ r ⬝ᵥ z.value.ray ≠ 0 ∧ (z.cost:ℝ) ≤ fee i z.value)
    (_ : Default a w post fee) (_ : Empty a w post),
    let y := p v u a E F B w h ask
    ∃ j, Witness a E F B h post j y.value ∧
      (y.cost:ℝ) ≤ nodeFee U (small g) (Fintype.card V) M (y.value.chosen.card+w.card) +
        ∑ i, fee i (j i)

variable [DecidableEq K]

def sparse (K : Type) [Field K] [DecidableEq K] (g₀ : Kernels) : Processor K :=
  fun v u => node v u g₀

theorem sparse_ok {g₀ : Kernels} {ε S T' C D : ℝ} (real : MM.Realizes g₀ ε S T' C D)
    (sc : Scale C D ε (6*(N+1)) M U) : Engine K (sparse K g₀) N M U := by
  refine ⟨sc.large,?_⟩
  intro V I _ _ _ _ g a E F B w post fee ask q v u h
  exact node_ok real (sc.smaller real (Nat.mul_le_mul_left 6 (Nat.succ_le_succ q))) v u h

end
end FastLDMI.DTree
