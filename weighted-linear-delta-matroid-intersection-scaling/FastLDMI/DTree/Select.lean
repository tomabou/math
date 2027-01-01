import FastLDMI.DTree.Recover

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Recovering a shortest set of provisional choices in O((1+b)(1+A)) -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}

namespace Split
variable {x : Split g}


open Match
variable {E : Matrix Bool Bool K} {F : Matrix Bool V K}
  {f : Access Bool V K} [DecidableEq K]

def choose (x : Split g) (u : Index I) (a : Heads g) (f : Access Bool V K) :
    Result (Heads g) :=
  let y := x.scan f
  match y.value with
  | none => ⟨a,y.cost+steps [.read,.read,.jump,.read,.jump,.read,.write]⟩
  | some k =>
    let z := recover u a k.pairs
    ⟨z.value,y.cost+z.cost+steps [.read,.read,.jump,.read,.jump,.read,.read,.read,
      .read,.jump,.write]⟩

omit [DecidableEq K] in
theorem minimum {z : Win Bool V} (u : Index I)
    (h : Correct (copies (Port.hub a) E F B) univ univ (some z)) :
    Best a (recover u a z.pairs).value E F B ∧ z.pairs.length ≤ Fintype.card V := by
  obtain ⟨r,p,_,e,y⟩ := h
  have t : z.terms.toFinset = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [r.2.2.1,card_univ,Fintype.card_bool])
  have q := r.2.2.2
  rw [t] at q
  obtain ⟨m,s⟩ := recovered u q
  rw [List.toFinset_card_of_nodup p] at m
  refine ⟨⟨s,fun b w => ?_⟩,by rw [← List.toFinset_card_of_nodup p]; exact card_le_univ _⟩
  obtain ⟨d,v,k⟩ := choose_header a b E F B
  rw [m,e,← v]
  exact y univ d ⟨subset_univ _,subset_univ _,by simp,(k.mpr w)⟩

theorem choose_ok (x : Split g) (u : Index I)
    (t : Alt E) (q : Alt B)
    (s : Serves f (copies (Port.hub a) E F B))
    (success : ∃ z, IsUnit (table a (atoms K z) E F B).det) :
    Best a (x.choose u a f).value E F B ∧
    (x.choose u a f).cost ≤ 14000000000*(small g+1)*(Fintype.card V+1) := by
  obtain ⟨r,k⟩ := x.scan_ok t q s
  rw [x.largest.side_eq] at k
  dsimp only [choose]
  cases e : (x.scan f).value with
  | none =>
    rw [e] at r
    obtain ⟨b,z⟩ := success
    obtain ⟨d,_,m⟩ := choose_header a b E F B
    exact (r univ d ⟨subset_univ _,subset_univ _,by simp,m.mpr z⟩).elim
  | some y =>
    rw [e] at r
    obtain ⟨b,z⟩ := minimum u r
    refine ⟨b,?_⟩
    change (x.scan f).cost+(recover u a y.pairs).cost+11 ≤ _
    have c : u.len ≤ small g + 1 := by
      rw [u.length,← x.largest.side_eq]; exact groups_le a _
    have h₀ : (recover u a y.pairs).cost ≤
        9+(18+11*Fintype.card V)*(small g+1) :=
      (recover_cost ..).trans (by gcongr)
    unfold scanFee at k
    nlinarith [Nat.zero_le (small g * Fintype.card V)]

end Split

end
end FastLDMI.DTree
