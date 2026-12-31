import NR53.Deck
import NR53.PoolRebuild

/-! Recover actual matrix addresses of the test and the source after the row/column permutation. The lookups use equality of one index per scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
open Pool Wedge.Recover
variable {K : Type} {f : K → ℕ} {N : ℕ}

def axisId (l r : Ids) (i : ℕ) :=
  if i < l.1 then l.2 i else r.2 (i-l.1)

def find (l r : Ids) (k : ℕ) := largest (fun i => decide (axisId l r i = k))
   (fun _ => 0) (l.1+l.1)

def code (x : Deck) (N : ℕ) (i : ℕ) :=
  if i < N then if x.flex i then 1 else 2+i else 0

def tags (x : Deck) (N : ℕ) : Tags :=
  let l := x.heads true
  let r := x.heads false
  ((find l r (N+1),find l r N),tab 0 (l.1+l.1) (fun i => x.code N (axisId l r i)))

namespace Names
variable (a : Names x f) (d : x.n false = x.n true)

theorem read (v : K) :
    axisId (x.heads true) (x.heads false) (Pool.slot (a.combined d) v).val = f v := by
  let e := a.combined d
  obtain ⟨i,rfl⟩ := e.surjective v
  change axisId _ _ (Pool.slot e (e i)).val = f (e i)
  rw [Pool.slot,Equiv.trans_apply,e.symm_apply_apply]
  rcases i with i|i
  · simp only [finSumFinEquiv_apply_left,Fin.val_castAdd]
    rw [axisId,ite_eq_left (show i.val < (x.heads true).1 from i.isLt)]; exact (a.left d i).symm
  simp only [finSumFinEquiv_apply_right,Fin.val_natAdd]
  rw [axisId,← show x.n true = (x.heads true).1 from rfl,ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]
  exact (a.right d i).symm

theorem locate (v : K) :
    find (x.heads true) (x.heads false) (f v) = (Pool.slot (a.combined d) v).val := by
  let e := Pool.slot (a.combined d)
  let L := x.heads true
  let R := x.heads false
  let g := fun i => decide (axisId L R i = f v)
  have t : 0 < L.1+L.1 := Nat.zero_lt_of_lt (e v).isLt
  have z : find L R (f v) < L.1+L.1 := (largest_bound g (fun _ => 0) _).elim id
    (fun r => r.trans_lt t)
  have u := (largest_spec g (fun _ => 0) _ _ (e v).isLt (decide_eq_true (a.read d v))).1
  obtain ⟨i,h⟩ := e.surjective (⟨_,z⟩ : Fin (x.n true+x.n true))
  have m : (e i).val = find L R (f v) := congrArg Fin.val h
  have r : f i = f v := (a.read d i).symm.trans
    ((congrArg (axisId L R) m).trans (of_decide_eq_true u))
  exact (m.symm.trans (congrArg (fun j => (e j).val) (a.inj r)))

theorem value (v : K) :
    (x.tags N).2 (Pool.slot (a.combined d) v).val = x.code N (f v) := by
  dsimp only [tags]
  rw [← show x.n true = (x.heads true).1 from rfl,tab_in _ _ (Pool.slot (a.combined d) v).isLt,a.read d v]
end Names

end Deck
end NR53.Recovery
