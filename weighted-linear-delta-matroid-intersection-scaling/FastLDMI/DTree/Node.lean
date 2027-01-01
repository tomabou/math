import FastLDMI.DTree.Ports
import FastLDMI.DTree.Realize
import FastLDMI.DTree.Power

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # One output-sensitive node, including provisional trial searches -/

open Arms.Dag MM Online
variable {E : Matrix Bool Bool K} {F : Matrix Bool V K}
    {w : Finset I} {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {g₀ : Kernels} {ε S T' C D : ℝ} {M : ℕ} {U : ℝ}

def nodeFee (U : ℝ) (b A M k : ℕ) :=
  U * ((20000000000*(b+1)*(A+1+M*(k+1)):ℕ):ℝ)

theorem nodeFee_ge {b A k M : ℕ} (u : 1 ≤ U) :
    ((120*(b+1)*(A+1)+14000000000*(b+1)*(A+1)+28:ℕ):ℝ) + Split.feeAt U b A M k ≤
      nodeFee U b A M k := by
  unfold Split.feeAt nodeFee
  refine (add_le_add (le_mul_of_one_le_left (by positivity) u) le_rfl).trans ?_
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans u)
  rw [Nat.cast_le]
  nlinarith [Nat.zero_le (b*A),Nat.zero_le (b*M*k),Nat.zero_le (M*k),Nat.zero_le (b*M)]

theorem nodeFee_apply {x y z b A M k : ℕ} {l : ℝ}
    (u : 1 ≤ U) (p : x ≤ 120*(b+1)*(A+1)) (q : y ≤ 14000000000*(b+1)*(A+1))
    (r : (z:ℝ) ≤ Split.feeAt U b A M k + l) :
    ((x+y+z+28:ℕ):ℝ) ≤ nodeFee U b A M k + l := by
  rw [add_right_comm _ z 28,Nat.cast_add]
  refine (add_le_add (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.add_le_add p q) 28)) r).trans ?_
  rw [← add_assoc]
  exact add_le_add (nodeFee_ge u) le_rfl

variable [DecidableEq K]

def node (v : Index V) (u : Index I) (g₀ : Kernels)
    (a : Heads g) (E : Matrix Bool Bool K) (F : Matrix Bool V K) (B : Matrix V V K)
    (w : Finset I) (h : V) (ask : Children g K) : Result (Answer V K) :=
  let x := split u v g h
  let m := x.value.choose u a (Match.read a E F B)
  let y := x.value.realize v u g₀ a m.value E F B w h ask
  ⟨y.value,x.cost+m.cost+y.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.write]⟩

set_option maxHeartbeats 420000 in
theorem node_ok (real : MM.Realizes g₀ ε S T' C D)
    (sc : Scale C D ε (6*(Fintype.card V+1)) M U)
    (v : Index V) (u : Index I) (h : V) (t : Alt E) (q : Alt B)
    (success : ∃ z, IsUnit (table a (atoms K z) E F B).det)
    (hold : Prop) (keeps : hold → IsUnit (table a (atoms K a) E F B).det)
    (calls : ∀ i (r : Part g i → K), r ≠ 0 → (hold → r (a i) ≠ 0) →
      let z := ask i r
      post i z.value ∧ r ⬝ᵥ z.value.ray ≠ 0 ∧ (z.cost:ℝ) ≤ fee i z.value)
    (f : Default a w post fee) (e : Empty a w post) :
    let y := node v u g₀ a E F B w h ask
    ∃ j, Witness a E F B h post j y.value ∧
      (y.cost:ℝ) ≤ nodeFee U (small g) (Fintype.card V) M (y.value.chosen.card+w.card) +
        ∑ i, fee i (j i) := by
  let x := split u v g h
  let m := x.value.choose u a (Match.read a E F B)
  let y := x.value.realize v u g₀ a m.value E F B w h ask
  have x₀ := split_cost u v a h
  obtain ⟨r,s⟩ := x.value.choose_ok u t q (Match.read_ok a E F B) success
  have rs : ∀ i, Pays post fee ask i (dummy K m.value i) := by
    intro i r₀ k p
    refine calls i r₀ k (fun l => ?_)
    change r₀ ⬝ᵥ Star.unitVec K (m.value i) ≠ 0 at p
    rw [Star.dot_unit,show m.value = a from r.empty (keeps l)] at p
    exact p
  obtain ⟨j,p,o⟩ := x.value.realize_ok (post:=post) (fee:=fee) (ask:=ask) (w:=w) (z:=m.value) real sc v u h t q r rs f e
  refine ⟨j,p,?_⟩
  exact nodeFee_apply sc.large x₀ s o

end
end FastLDMI.DTree
