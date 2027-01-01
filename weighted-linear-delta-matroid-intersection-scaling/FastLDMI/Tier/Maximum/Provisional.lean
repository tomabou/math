import FastLDMI.Tier.Maximum.Frame

/-! # Recovering a suitable assignment of one initial arm per group -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



theorem corner_alt (l : T → V) (q : Alt B) : Alt (-(B.submatrix l l)) :=
  ⟨fun i => (congrArg Neg.neg (q.diag (l i))).trans neg_zero,
    fun i j => congrArg Neg.neg (q.skew (l i) (l j))⟩

theorem copies_eq (m : V → V) (l : T → V) (q : Alt B) :
    copies m (-(B.submatrix l l)) (-(B.submatrix l id)) B =
      (fun i j => -Port.copy l m B i j) := by
  funext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> try rfl
  · exact (neg_neg _).trans (q.skew (l j) (m i))
  · exact (neg_neg _).trans (q.skew (l j) i)

def initial (u : DTree.Registry g) (v : Index V) (p : Finset V) :=
  let d := Match.decode v id p
  let b := DTree.recover u.labels u.head d.value
  (⟨b.value,d.cost+b.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.write]⟩ : Result (Heads g))

theorem initial_spec (u : DTree.Registry g) (v : Index V) (p : Finset V) (l : T → V)
    (q : Alt B) (d : Reg (Port.copy l (Port.hub u.head) B) (axes univ p)) :
    IsUnit (table u.head (atoms K (initial u v p).value)
      (-(B.submatrix l l)) (-(B.submatrix l id)) B).det ∧
    (initial u v p).cost ≤ 100*(Fintype.card V+1)^2 := by
  let y := Match.decode v id p
  obtain ⟨a,t,c⟩ := Match.decode_ok v id p Function.injective_id
  rw [image_id] at a
  have e : Complete (copies (Port.hub u.head) (-(B.submatrix l l))
      (-(B.submatrix l id)) B) y.value.toFinset := by
    rw [Complete,copies_eq _ _ q,show y.value.toFinset = p from a]
    exact DTree.Root.negate d
  have k := DTree.recover_cost u.labels u.head y.value
  have z : y.value.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup t]
    exact card_le_univ _
  rw [u.labels.length] at k
  rw [v.length] at c
  refine ⟨(DTree.recovered u.labels e).2,?_⟩
  change y.cost+(DTree.recover u.labels u.head y.value).cost+14 ≤ _
  have b : (DTree.recover u.labels u.head y.value).cost ≤
      9+(18+11*Fintype.card V)*Fintype.card V :=
    k.trans (by have := labels_le u; gcongr)
  change y.cost ≤ _ at c
  nlinarith [Nat.zero_le (Fintype.card V)]

end
end FastLDMI.Tier.Maximum
