import FastLDMI.DTree.Reserve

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

/-! # Scalar trial and response across a changed component -/

namespace Wire
variable {r : W → K} {v : Index W}

def cell (d : Batch.Frame V K) (s : Traverse.Entry V K) (ρ : W → V)
    (o i j : W) : Result K :=
  let x := ρ i
  let y := ρ j
  let q := s.item.low.q
  let a := if i = o then -(q x) else q x
  let b := if j = o then -(q y) else q y
  ⟨if a = b then d.disk.linear x y else 0,
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,
      .read,.read,.add,.read,.read,.jump,.read,.read,.read,.read,.add,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.write]⟩

omit [Fintype V] [Fintype W] in
theorem cell_eq {d : Batch.Frame V K} (q : s.frame = some d)
    (ρ : W → V) (o h i j : W) :
    (cell d s ρ o i j).value = wire s ρ o h i j := by
  have e : (d.collect s.item.hub).linear = d.disk.linear := by
    unfold Batch.Frame.collect; split <;> rfl
  simp [wire,arrow,q,cell,Packet.read,lead_apply,Packet.source,Disk.pack,e,flipPrice]

def entry (d : Batch.Frame V K) (s : Traverse.Entry V K) (ρ : W → V) (o : W)
    (r : W → K) (left : Bool) (i j : W) :=
  let c := if left then cell d s ρ o j i else cell d s ρ o i j
  (⟨if left then r j * c.value else c.value * r j,c.cost+steps
    [.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.jump,
      .read,.read,.read,.mul,.write]⟩ : Result K)

def action (s : Traverse.Entry V K) (ρ : W → V) (o h : W) (r : W → K)
    (left : Bool) : W → K :=
  if left then r ᵥ* wire s ρ o h else wire s ρ o h *ᵥ r

omit [Fintype V] in
theorem entry_ok {d : Batch.Frame V K} (q : s.frame = some d) (v : Index W)
    (ρ : W → V) (o h : W) (r : W → K) (left : Bool) (i : W) :
    let z := v.total (entry d s ρ o r left i)
    z.value = action s ρ o h r left i ∧ z.cost ≤ 7+62*v.len := by
  obtain ⟨a,b⟩ := v.total_spec (n:=51) (entry d s ρ o r left i)
    (fun j => by cases left <;> exact le_rfl)
  refine ⟨a.trans ?_,b⟩
  cases left <;> simp [entry,action,cell_eq q ρ o h,dotProduct,mulVec,vecMul]

def applyTo (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o : W)
    (r : W → K) (left : Bool) : Result (W → K) :=
  match s.frame with
  | none => ⟨r,steps [.read,.read,.jump,.read,.write]⟩
  | some d =>
    let z := v.fill 0 (fun i => v.total (entry d s ρ o r left i))
    ⟨z.value,z.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.jump,.write]⟩

omit [Fintype V] in
theorem apply_ok (v : Index W) (s : Traverse.Entry V K) (ρ : W → V) (o h : W)
    (r : W → K) (left : Bool) :
    let z := applyTo v s ρ o r left
    z.value = action s ρ o h r left ∧
      z.cost ≤ 30+80*(volume s*(Fintype.card W)^2) := by
  haveI : Nonempty W := ⟨o⟩
  have p : 0 < Fintype.card W := Fintype.card_pos
  unfold applyTo volume
  cases q : s.frame with
  | none =>
    simp only [action,wire_eq ρ o h q,vecMul_one,one_mulVec,ite_self]
    exact ⟨trivial,by simp [steps]⟩
  | some d =>
    obtain ⟨a,b⟩ := v.fill_spec 0 (fun i => v.total (entry d s ρ o r left i)) _
      (fun i => (entry_ok q v ρ o h r left i).1) (fun i => (entry_ok q v ρ o h r left i).2)
    rw [v.length] at b
    refine ⟨a,?_⟩
    simp only [steps,List.length_cons,List.length_nil,one_mul]
    nlinarith

end Wire

end
end FastLDMI.DTree
