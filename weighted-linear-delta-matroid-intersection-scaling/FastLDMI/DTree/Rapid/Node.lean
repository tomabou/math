import FastLDMI.DTree.Rapid.Realize
import FastLDMI.DTree.Machine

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

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # Dense trial selection and answer extraction -/

def node (v : Index V) (u : Index I) (g₀ : Kernels)
    (a : Heads g) (E : Matrix Bool Bool K) (F : Matrix Bool V K) (B : Matrix V V K)
    (w : Finset I) (h : V) (ask : Children g K) : Result (Answer V K) :=
  let x := split u v g h
  let m := x.value.choose u a (Match.read a E F B)
  let y := Rapid.realize x.value v u g₀ a m.value E F B w h ask
  ⟨y.value,x.cost+m.cost+y.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.write]⟩

set_option maxHeartbeats 420000 in
theorem node_ok {E : Matrix Bool Bool K} {F : Matrix Bool V K}
    (real : MM.Realizes g₀ ε S T' C D)
    (sc : Quote C D ε (6*(Fintype.card V+1)) U H)
    (v : Index V) (u : Index I) (h : V) (t : Alt E) (q : Alt B)
    (success : ∃ z, IsUnit (table a (atoms K z) E F B).det)
    (hold : Prop) (keeps : hold → IsUnit (table a (atoms K a) E F B).det)
    (calls : ∀ i (r : Part g i → K), r ≠ 0 → (hold → r (a i) ≠ 0) →
      let z := ask i r
      post i z.value ∧ r ⬝ᵥ z.value.ray ≠ 0 ∧ (z.cost:ℝ) ≤ fee i z.value)
    (f : Default a w post fee) (e : Empty a w post) :
    let y := node v u g₀ a E F B w h ask
    ∃ j, Witness a E F B h post j y.value ∧
      (y.cost:ℝ) ≤ nodeFee H (small g) (Fintype.card V) 0 (y.value.chosen.card+w.card) +
        ∑ i, fee i (j i) := by
  let x := split u v g h
  let m := x.value.choose u a (Match.read a E F B)
  let y := Rapid.realize x.value v u g₀ a m.value E F B w h ask
  have x₀ := split_cost u v a h
  obtain ⟨r,s⟩ := x.value.choose_ok u t q (Match.read_ok a E F B) success
  have rs : ∀ i, Pays post fee ask i (dummy K m.value i) := by
    intro i r₀ k p
    refine calls i r₀ k (fun l => ?_)
    change r₀ ⬝ᵥ Star.unitVec K (m.value i) ≠ 0 at p
    rw [Star.dot_unit,show m.value = a from r.empty (keeps l)] at p
    exact p
  obtain ⟨j,p,o⟩ := Rapid.realize_ok (x:=x.value) (post:=post) (fee:=fee) (ask:=ask) (w:=w) (z:=m.value) real sc v u h t q r rs f e
  refine ⟨j,p,?_⟩
  exact nodeFee_apply sc.large x₀ s o

end Rapid

end
end FastLDMI.DTree
