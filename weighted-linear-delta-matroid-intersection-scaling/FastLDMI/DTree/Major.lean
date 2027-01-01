import FastLDMI.DTree.Sizes

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Picking the heavy child deterministically -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}


def tallest (p : Rows g) (j : I) : List I → Result (I × ℕ)
  | [] => ⟨(j,0),steps [.read,.jump,.read,.write,.write]⟩
  | i::l =>
    let u := Seq.count (p i).list
    let z := tallest p j l
    ⟨if z.value.2 < u.value then (i,u.value) else z.value,
      u.cost+z.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
        .jump,.read,.read,.read,.jump,.read,.read,.write,.write]⟩

omit [DecidableEq V] [Fintype I] in
theorem tallest_ok (p : Rows g) (j : I) (l : List I) :
    let x := tallest p j l
    x.value.2 ≤ Fintype.card (Part g x.value.1) ∧
    (∀ i ∈ l, Fintype.card (Part g i) ≤ x.value.2) ∧
    x.cost ≤ 5+(23+5*Fintype.card V)*l.length := by
  induction l with
  | nil => simp [tallest,steps]
  | cons i l h =>
    obtain ⟨u,o,t⟩ := h
    have s : (p i).list.length = Fintype.card (Part g i) := (p i).length
    have k : (p i).list.length ≤ Fintype.card V :=
      s.le.trans (Fintype.card_subtype_le _)
    simp only [tallest,Seq.count_eq,List.length_cons,steps,List.length_nil]
    refine ⟨?_,?_,?_⟩
    · split
      · exact s.le
      exact u
    · intro r e
      rcases List.mem_cons.mp e with e|e
      · subst r; split <;> omega
      have w := o r e
      split <;> omega
    rw [mul_add,mul_one]
    omega

structure Split (g : V → I) [Fintype V] [DecidableEq I] where
  major : I
  largest : Largest g major
  rows : Rows g
  light : Index (Side g major)

def split (u : Index I) (v : Index V) (g : V → I) (h : V) : Result (Split g) :=
  let p := rows u v g
  let m := tallest p.value (g h) u.list
  have s : Largest g m.value.1 := by
    obtain ⟨e,n,_⟩ := tallest_ok p.value (g h) u.list
    exact fun i => (n i (u.contains i)).trans e
  let x := subsetList v g m.value.1
  ⟨⟨m.value.1,s,p.value,x.value⟩,p.cost+m.cost+x.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
      .read,.jump,.read,.read,.read,.write,.write,.write]⟩

omit [DecidableEq V] in
theorem split_cost (u : Index I) (v : Index V) (a : Heads g) (h : V) :
    (split u v g h).cost ≤ 120*(small g + 1)*(Fintype.card V+1) := by
  let p := rows u v g
  let m := tallest p.value (g h) u.list
  have t := rows_cost u v g
  have s := (tallest_ok p.value (g h) u.list).2.2
  have q := subset_cost v g m.value.1
  have k := groups_le a (split u v g h).value.major
  rw [(split u v g h).value.largest.side_eq] at k
  rw [v.length,u.length] at t
  rw [v.length] at q
  change m.cost ≤ 5+(23+5*Fintype.card V)*u.len at s
  rw [u.length] at s
  change p.cost ≤ _ at t
  change p.cost+m.cost+(subsetList v g m.value.1).cost+22 ≤ _
  nlinarith [Nat.mul_le_mul_right (Fintype.card V) k,Nat.zero_le (small g * Fintype.card V)]

end
end FastLDMI.DTree
