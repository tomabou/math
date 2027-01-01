import FastLDMI.Window.Cells.Stand
import FastLDMI.DTree.Dynamic
import FastLDMI.DTree.Subtype
import FastLDMI.DTree.Number

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Boxes
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C : Finset V} {k n N : ℕ}

open DTree (Index)

def dim : List U → Result ℕ
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | _::l =>
    let p := dim l
    ⟨p.value+1,p.cost+steps [.read,.jump,.read,.read,.add,.write]⟩

theorem dim_ok (l : List U) : (dim l).value = l.length ∧ (dim l).cost = 3+6*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [dim,List.length_cons]
    change (dim l).value+1 = _ ∧ (dim l).cost+6 = _
    omega

def number (a : Index U) : Result ℕ := dim a.list

theorem number_len (a : Index U) : (number a).value = a.len := (dim_ok a.list).1

def order (n : ℕ) : Axis (Fin n) := .fin n ⟨1,0,0,0⟩

theorem length (n : ℕ) : (order n).len = n := by rw [Axis.length_eq,Fintype.card_fin]

theorem indices (n : ℕ) : (Index.numbers n).value.list = (order n).indices := by
  rw [order,Axis.indices]
  exact (Index.ranging_spec _).1

structure Box (V : Type) where
  n : ℕ
  out : Fin n → V
  into : V → Fin n

def Box.ax (b : Box V) := order b.n

def Safe (C : Finset V) (b : Box V) : Prop :=
  b.n = C.card ∧ Recode.Zone (· ∈ C) b.out b.into

def collect (v : Axis V) (C : Finset V) : Result (Index C) :=
  Index.filter (.ofAxis v) (· ∈ C) (fun i => ⟨decide (i ∈ C),steps [.read,.read,.read]⟩)
    (fun _ => decide_eq_true_iff)

theorem collect_time (v : Axis V) (C : Finset V) : (collect v C).cost ≤ 7+13*v.len :=
  Index.filter_cost (n:=3) _ _ _ _ (fun _ => le_rfl)

theorem collect_len (v : Axis V) (C : Finset V) : (collect v C).value.len = C.card :=
  (Index.length _).trans (Fintype.card_coe C)

def key (b : C ≃ Fin n) (h : 0 < n) (i : V) : Result (Fin n) :=
  ⟨if t : i ∈ C then b ⟨i,t⟩ else ⟨0,h⟩,
    steps [.read,.read,.read,.jump,.read,.read,.read,.write]⟩

def build (v : Axis V) (b : C ≃ Fin n) (h : 0 < n) : Result (Box V) :=
  let y := Cells.tab v (key b h)
  let o := Index.numbers n
  ⟨⟨n,fun i => (b.symm i).val,y.value⟩,y.cost+o.cost+
    steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩

theorem build_ok (v : Axis V) (b : C ≃ Fin n) (h : 0 < n) :
    Safe C (build v b h).value ∧ (build v b h).cost ≤ 36 + 13*v.len + 16*(n+1)^2 := by
  have a := Fintype.card_congr b
  rw [Fintype.card_coe,Fintype.card_fin] at a
  refine ⟨⟨a.symm,⟨⟨fun i j p => b.symm.injective (Subtype.ext p),
      fun i => (b.symm i).property,fun i w => ⟨b ⟨i,w⟩,?_⟩⟩,?_⟩⟩,?_⟩
  · exact congrArg Subtype.val (b.symm_apply_apply ⟨i,w⟩)
  · intro i t
    change (b.symm (if u : i ∈ C then b ⟨i,u⟩ else ⟨0,h⟩)).val = i
    rw [dif_pos t,b.symm_apply_apply]
  change (Cells.tab v (key b h)).cost+(Index.numbers n).cost+32 ≤ _
  have y := Cells.tab_le v (f:=key b h) (n:=8) (fun _ => le_rfl)
  have o := Index.numbers_cost n
  omega

end Boxes

end
end FastLDMI.Gliding
