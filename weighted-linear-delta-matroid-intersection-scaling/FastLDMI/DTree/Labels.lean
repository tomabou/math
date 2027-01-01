import FastLDMI.DTree.Fruit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # Enumerating a dynamic partition

Each new key is compared to all distinct keys already encountered.
The number of comparisons is bounded by |W| times the number of parts.
This avoids any assumed initialization of a full dictionary on V.
-/

namespace Index
variable {l : List W} {n : ℕ}

def any (f : W → Result Bool) : List W → Result Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i::l =>
    let x := f i
    let y := any f l
    ⟨x.value || y.value,x.cost+y.cost+steps
      [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.write]⟩

omit [Fintype W] [DecidableEq W] in
theorem any_spec {p : W → Prop} (f : W → Result Bool) (l : List W)
    (b : ∀ i, (f i).value ↔ p i) (h : ∀ i, (f i).cost ≤ n) :
    ((any f l).value ↔ ∃ i ∈ l, p i) ∧ (any f l).cost ≤ 3+(12+n)*l.length := by
  induction l with
  | nil => simp [any,steps]
  | cons i l ih =>
    simp only [any,Bool.or_eq_true,b,ih.1,List.mem_cons,steps,List.length_nil,List.length_cons]
    refine ⟨by grind,?_⟩
    have := h i
    rw [mul_add,mul_one]
    omega

def keys (g : W → I) : List W → Result (List I)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i::l =>
    let x := keys g l
    let j := g i
    let q := any (fun k => ⟨decide (k = j),steps [.read,.read,.jump,.write]⟩) x.value
    ⟨if q.value then x.value else j::x.value,x.cost+q.cost+steps
      [.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.write,.read,.read,
        .read,.jump,.read,.jump,.read,.read,.write,.write]⟩

omit [Fintype W] [DecidableEq W] in
theorem keys_spec (g : W → I) (l : List W) :
    let x := keys g l
    x.value.Nodup ∧ (∀ j, j ∈ x.value ↔ ∃ i ∈ l, g i = j) ∧
      x.cost ≤ 3+(23+16*Fintype.card I)*l.length := by
  induction l with
  | nil => simp [keys,steps]
  | cons i l ih =>
    let x := keys g l
    obtain ⟨p,u,k⟩ := ih
    let f := fun j => (⟨decide (j = g i),4⟩ : Result Bool)
    obtain ⟨t,h⟩ := any_spec (n:=4) (p:=fun j => j = g i) f x.value
      (fun _ => decide_eq_true_iff) (fun _ => le_rfl)
    have y : (any f x.value).value ↔ g i ∈ x.value := by simpa using t
    have r : x.value.length ≤ Fintype.card I := by
      rw [← List.toFinset_card_of_nodup p]
      exact card_le_univ _
    have a : (any f x.value).cost ≤ 3+16*Fintype.card I :=
      h.trans (by gcongr)
    change x.value.Nodup at p
    change ∀ j, j ∈ x.value ↔ _ at u
    change x.cost ≤ _ at k
    simp only [keys,List.mem_cons,List.length_cons]
    constructor
    · change (if (any f x.value).value then x.value else g i::x.value).Nodup
      split
      · exact p
      exact List.nodup_cons.mpr ⟨mt y.mpr (by assumption),p⟩
    refine ⟨?_,?_⟩
    · intro j
      change j ∈ (if (any f x.value).value then x.value else g i::x.value) ↔ _
      split <;> grind
    change x.cost + (any f x.value).cost + 20 ≤ _
    rw [mul_add,mul_one]; omega

def labels (v : Index W) (G : W → V) : Result (Index (Names G)) :=
  let x := keys (name G) v.list
  have a := keys_spec (name G) v.list
  ⟨⟨x.value,a.1,fun j => (a.2.1 _).mpr (by
    obtain ⟨i,_,w⟩ := mem_image.mp j.property
    exact ⟨i,v.contains i,Subtype.ext w⟩)⟩,x.cost+steps [.read,.read,.jump,.write]⟩

omit [Fintype V] [DecidableEq W] in
theorem labels_work (v : Index W) (G : W → V) :
    (labels v G).cost ≤ 7+(23+16*Fintype.card (Names G))*v.len := by
  have t := (keys_spec (name G) v.list).2.2
  change (keys (name G) v.list).cost + 4 ≤ _
  unfold len; omega

end Index

end
end FastLDMI.DTree
