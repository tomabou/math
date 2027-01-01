import FastLDMI.DTree.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The initial test, including its active-subtable factorization -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]
    {M : ℕ} {U : ℝ} {A : LDMI.Mat (Slots T I R) K}
    {u : Index I} {v : Index V} {o : Index (Axes T I)}


def propose (o : Index (Axes T I)) (p : Layout g T R) (g₀ : Kernels)
    (a z : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (j : I) (d : Finset I) (A : LDMI.Mat (Slots T I R) K) (r : Replies g K) :=
  let x := start p g₀ d A r
  let y := extract o x.value.2 d ∅ (arm T j)
  let t := inspect o a z E F B j (p.rows j) y.value
  (⟨t.value,x.cost+y.cost+t.cost+steps [.read,.read,.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.write,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.write]⟩ : Result (Part g j → K))

def termCost (n h : ℕ) := 44+42*n+(26+125*n)*h

theorem propose_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Scale C D ε p.slots.len M U)
    (o : Index (Axes T I)) (t : Alt E) (q : Alt B)
    (m : A = Slots.read a E F B (deck T K z ψ))
    (s : Quiet a (atoms K z) d) (k : j ∈ d)
    (u : IsUnit (table a (atoms K z) E F B).det) :
    let y := propose o p g₀ a z E F B j d A (dummy K z)
    y.value = test a (atoms K z) E F B j ∧
    (y.cost:ℝ) ≤ startFee U p.slots.len M (Fintype.card T+2*d.card) +
      termCost o.len (p.rows j).len := by
  let x := start p g₀ d A (dummy K z)
  let y := extract o x.value.2 d ∅ (arm T j)
  obtain ⟨_,e,h₁,h₂⟩ := boot (r:=dummy K z) h sc t q (models z ψ) m s u
  have a₁ : arm T j ∈ window T d := (arm_mem d j).mpr k
  obtain ⟨r,e₁⟩ := extract_ok o t q e a₁
  rw [h₁,List.length_nil] at e₁
  change y.value = clip d (((table a (atoms K z) E F B)⁻¹).col (arm T j)) at r
  have w := inspect_ok o a z E F B j (p.rows j) y.value
  refine ⟨w.1.trans ?_,?_⟩
  · rw [r,question_clip s F (clip_solution s t q u a₁).1]; rfl
  have r' : y.cost+(inspect o a z E F B j (p.rows j) y.value).cost+28 ≤
      termCost o.len (p.rows j).len := by
    change y.cost ≤ _ at e₁
    unfold termCost
    nlinarith only [e₁,w.2]
  change ((x.cost+y.cost+(inspect o a z E F B j (p.rows j) y.value).cost+28:ℕ):ℝ) ≤ _
  rw [show ∀ i k m : ℕ, i+k+m+28 = i+(k+m+28) by omega]
  exact (Nat.cast_add _ _).le.trans (add_le_add h₂ (Nat.cast_le.mpr r'))

end Online

end
end FastLDMI.DTree
