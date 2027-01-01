import FastLDMI.DTree.Number

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Transporting minimum cardinality through the two index lists -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}


def pool (α : P → T) := univ.image α

omit [DecidableEq P] [DecidableEq Q] in
theorem compress (a : Function.Injective α) (b : Function.Injective β)
    (h : Eligible A (pool α) (pool β) t s) :
    ∃ r d, (HI.plain (restricted A α β) univ).tight r d ∧ r.card = 2 ∧ d.card = s.card := by
  obtain ⟨u,v,e,k⟩ := h
  obtain ⟨r,_,rfl⟩ := subset_image_iff.mp u
  obtain ⟨d,_,rfl⟩ := subset_image_iff.mp v
  rw [card_image_of_injective _ a] at e
  exact ⟨r,d,(HI.plain_tight ..).mpr ⟨subset_univ _,(tag_test a b A r d).mp k⟩,e,
    (card_image_of_injective _ b).symm⟩

omit [DecidableEq P] [DecidableEq Q] in
theorem no_win (a : Function.Injective α) (b : Function.Injective β)
    (h : HI.Correct (restricted A α β) none) :
    Correct A (pool α) (pool β) none := by
  intro t s c
  obtain ⟨r,d,n,e,_⟩ := compress a b c
  exact h r d n e

omit [DecidableEq P] [DecidableEq Q] in
theorem win (a : Function.Injective α) (b : Function.Injective β)
    {w : HI.Victory P Q} (h : HI.Correct (restricted A α β) (some w))
    {x : Win T V}
    (e : x.terms.toFinset = w.terminals.image α)
    (f : x.pairs.toFinset = w.pairs.image β)
    (n : x.terms.Nodup) (m : x.pairs.Nodup) (z : x.length = w.distance) :
    Correct A (pool α) (pool β) (some x) := by
  have h' : w.Valid (restricted A α β) := h
  have k := (HI.plain_tight ..).mp h'.chosen
  refine ⟨?_,m,n,?_,?_⟩
  · rw [e,f]
    exact ⟨image_mono _ (subset_univ _),image_mono _ (subset_univ _),
      (card_image_of_injective _ a).trans h'.terms,(tag_test a b A _ _).mpr k.2⟩
  · rw [← List.toFinset_card_of_nodup m,f,card_image_of_injective _ b,z,h'.count]
  intro t s u
  obtain ⟨r,d,t₁,t₂,t₃⟩ := compress a b u
  rw [z,← t₃]
  exact h'.lower _ _ t₁ t₂

def decode (u : Index P) (α : P → T) (t : Finset P) : Result (List T) :=
  let j := Seq.select (fun i => ⟨decide (i ∈ t),steps [.read,.read,.write]⟩) u.list
  let k := Seq.maps (fun i => ⟨α i,steps [.read,.read,.write]⟩) j.value
  ⟨k.value,j.cost+k.cost+steps [.read,.read,.jump,.read,.read,.jump,.write]⟩

omit [Fintype T] [Fintype P] in
theorem decode_ok (u : Index P) (α : P → T) (t : Finset P) (a : Function.Injective α) :
    (decode u α t).value.toFinset = t.image α ∧ (decode u α t).value.Nodup ∧
    (decode u α t).cost ≤ 13+25*u.len := by
  let j := Seq.select (fun i => ⟨decide (i ∈ t),3⟩) u.list
  let k := Seq.maps (fun i => ⟨α i,3⟩) j.value
  have o : j.value = u.list.filter (fun i => decide (i ∈ t)) ∧ j.cost ≤ 3+13*u.len :=
    Seq.select_le (T:=3) _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  have p : k.value = j.value.map α ∧ k.cost ≤ 3+12*j.value.length :=
    Seq.maps_le (T:=3) _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  change k.value.toFinset = _ ∧ k.value.Nodup ∧ j.cost+k.cost+7 ≤ _
  rw [p.1,o.1]
  refine ⟨?_,(u.nodup.filter _).map a,?_⟩
  · ext i; simp [u.contains]
  have w : j.value.length ≤ u.len := by rw [o.1]; exact List.length_filter_le ..
  omega

end Match

end
end FastLDMI.DTree
