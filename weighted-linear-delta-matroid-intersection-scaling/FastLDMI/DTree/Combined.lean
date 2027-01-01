import FastLDMI.DTree.Subtype

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Composing dynamic lists of slots -/

open Arms.Dag Blocking MM
namespace Index
variable {A : Type} {n m k : ℕ} {l : List V} {p : V → MM.Result A}

open Blocking.Emit
omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]


def add (v : Index V) (u : Index I) : Result (Index (V ⊕ I)) :=
  let x := Seq.maps (fun i => ⟨(inl i : V ⊕ I),steps [.read,.write]⟩) v.list
  let y := Seq.maps (fun i => ⟨(inr i : V ⊕ I),steps [.read,.write]⟩) u.list
  let z := Seq.join y.value x.value
  have e : x.value = v.list.map inl :=
    (Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)).1
  have f : y.value = u.list.map inr :=
    (Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)).1
  have w : z.value = v.list.map inl ++ u.list.map inr := by simp [z,Seq.join_eq,e,f]
  ⟨⟨z.value,by
      rw [w,List.nodup_append]
      exact ⟨v.nodup.map Sum.inl_injective,u.nodup.map Sum.inr_injective,by simp⟩,
      fun i => by cases i <;> simp [w,v.contains,u.contains]⟩,
    x.cost+y.cost+z.cost+steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.write]⟩

theorem add_cost (v : Index V) (u : Index I) :
    (add v u).cost ≤ 19+19*v.len+11*u.len := by
  let x := Seq.maps (fun i => ⟨(inl i : V ⊕ I),2⟩) v.list
  let y := Seq.maps (fun i => ⟨(inr i : V ⊕ I),2⟩) u.list
  have e : x.value = v.list.map inl ∧ x.cost ≤ 3+11*v.len :=
    Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  have f : y.value = u.list.map inr ∧ y.cost ≤ 3+11*u.len :=
    Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  change x.cost+y.cost+(Seq.join y.value x.value).cost+10 ≤ _
  rw [Seq.join_eq,e.1,List.length_map]
  simp only
  unfold len at *
  omega

def bools : Index Bool := ⟨[false,true],by simp,by rintro (_|_) <;> simp⟩

def double (u : Index I) :=
  let x := add u u
  let y := add bools x.value
  (⟨y.value,x.cost+y.cost+steps [.read,.read,.jump,.read,.read,.write,.write,
    .read,.read,.jump,.write]⟩ : Result (Index (Axes Bool I)))

theorem double_cost [Fintype I] (u : Index I) : (double u).cost ≤ 87+52*u.len := by
  have a := add_cost u u
  have b := add_cost bools (u.add u).value
  rw [Index.length,Fintype.card_bool,Index.length,Fintype.card_sum,← u.length] at b
  simp only [double,steps,List.length_cons,List.length_nil]
  omega

end Index

end
end FastLDMI.DTree
