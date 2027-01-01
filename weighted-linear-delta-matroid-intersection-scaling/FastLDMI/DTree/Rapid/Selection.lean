import FastLDMI.DTree.Rapid.Ballot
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

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # Indexed supports for the next principal operation -/

def markMany (p : Online.Layout g T R) (all : Bool) :
    List I → Result (Slots T I R → Bool)
  | [] =>
    let y := p.slots.fill false (fun _ => ⟨false,steps [.write]⟩)
    ⟨y.value,y.cost+steps [.read,.jump,.read,.read,.read,.jump,.write]⟩
  | j::l =>
    let y := markMany p all l
    let z := markAt p all j y.value
    ⟨z.value,y.cost+z.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq V] in
theorem markMany_ok (p : Online.Layout g T R) (all : Bool) (l : List I) :
    (∀ i, (markMany p all l).value i = true ↔ i ∈ l.toFinset.biUnion (group p all)) ∧
    (markMany p all l).cost ≤ 15+8*p.slots.len + 27*mass g l := by
  induction l with
  | nil =>
    obtain ⟨a,t⟩ := p.slots.fill_spec false (fun _ => ⟨false,steps [.write]⟩)
      (fun _ => false) (fun _ => rfl) (n:=1) (fun _ => le_rfl)
    rw [markMany]
    dsimp only
    rw [a]
    exact ⟨by simp,(Nat.add_le_add_right t 7).trans (by omega)⟩
  | cons j l ih =>
    obtain ⟨a,t⟩ := markAt_ok p all j (markMany p all l).value
    rw [markMany]
    dsimp only
    refine ⟨fun i => ?_,(Nat.add_le_add_right (Nat.add_le_add ih.2 t) 14).trans ?_⟩
    · rw [a,ih.1,List.toFinset_cons,biUnion_insert,mem_union]
    rw [show mass g (j::l) = load g j + mass g l from rfl]
    unfold load; omega

def flags (x : Slots T I R → Bool) (i : Slots T I R) : Result Bool :=
  ⟨x i,steps [.read,.read,.write]⟩

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq V] in
theorem flagged (p : Online.Layout g T R) (l : List I) (i : Slots T I R) :
    (flags (markMany p true l).value i).value = true ↔ i ∈ sites p l :=
  (markMany_ok p true l).1 i

def locate (p : Online.Layout g T R) (l : List I) : Result (Index (sites p l) × Finset (Slots T I R)) :=
  let x := markMany p true l
  let v := p.slots.filter (· ∈ sites p l) (flags x.value) (flagged p l)
  ⟨(v.value,Blocking.Emit.bits x.value),x.cost + v.cost + steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.jump,.write,.read,.write]⟩

omit [DecidableEq V] in
theorem locate_is (p : Online.Layout g T R) (l : List I) :
    (locate p l).value.2 = sites p l := by
  ext i
  exact (Blocking.Emit.bits_mem ..).trans ((markMany_ok p true l).1 _)

omit [DecidableEq V] in
theorem locate_ok (p : Online.Layout g T R) (l : List I) :
    (locate p l).cost ≤ 34+21*p.slots.len + 27*mass g l := by
  have t := p.slots.filter_cost _ (flags (markMany p true l).value) (flagged p l) (n:=3) (fun _ => le_rfl)
  exact (Nat.add_le_add_right (Nat.add_le_add (markMany_ok p true l).2 t) 12).trans (by omega)

def pivotSet (p : Online.Layout g T R) (l : List I) {s : Finset (Slots T I R)}
    (v : Index s) : Result (Finset s) :=
  let x := markMany p false l
  let z := v.fill false fun i => ⟨x.value i.val,steps [.read,.read,.write]⟩
  ⟨Blocking.Emit.bits z.value,x.cost+z.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq V] in
theorem pivotSet_ok (p : Online.Layout g T R) (l : List I) {s : Finset (Slots T I R)}
    (v : Index s) :
    (pivotSet p l v).value = part s (swaps T R l) ∧
    (pivotSet p l v).cost ≤ 33+8*p.slots.len+27*mass g l+10*v.len := by
  let x := markMany p false l
  obtain ⟨a,t⟩ := v.fill_spec false (fun i => ⟨x.value i.val,steps [.read,.read,.write]⟩)
    (fun i => x.value i.val) (fun _ => rfl) (n:=3) (fun _ => le_rfl)
  dsimp only [pivotSet]
  rw [a]
  refine ⟨?_,(Nat.add_le_add_right (Nat.add_le_add (markMany_ok p false l).2 t) 10).trans
    (by omega)⟩
  ext i
  rw [part_mem]
  exact (Blocking.Emit.bits_mem ..).trans ((markMany_ok p false l).1 _)

end Rapid

end
end FastLDMI.DTree
