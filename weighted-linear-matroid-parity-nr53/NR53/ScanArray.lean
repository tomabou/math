import NR53.SlotsOrder
import NR53.UpdateCode

/-! Materialize the ordinary one-augmentation decision problem.
Padding at the right of a wide product does not affect any read.
The returned Boolean answers the decision problem only. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {a : Roster}

section
open Elim

section

def basicCell (x : Input F) (a : Roster) (i k : ℕ) : F :=
  if k < 2*a.1.1 then x.2.1 i (2*a.1.2 (k/2)+k%2)
  else if i = a.2.1.2 (k - 2*a.1.1) then 1 else 0

def basic (x : Input F) (a : Roster) : Grid F := rectangle x.rows x.rows (basicCell x a)

def coords [DecidableEq F] (x : Input F) (a : Roster) : Grid F :=
  wide ((x.rows,x.rows),(invert x.rows (basic x a)).2,x.2.1) (x.rows+2*x.pairs)

def isGate (a : Roster) (i : ℕ) : Bool :=
  !(decide (i < 2*a.1.1)) && decide (i < rowCount a) && decide (i%2 = 1)

def realRow (a : Roster) (i : ℕ) := if i < 2*a.1.1 then i else a.1.1 + i/2
def realCol (a : Roster) (j : ℕ) := 2*a.2.2.2 ((j-rowCount a)/2) + j%2

def entry (a : Roster) (C : Grid F) (i j : ℕ) : F :=
  if j < rowCount a then 0 else if isGate a i then 0 else C (realRow a i) (realCol a j)

def materialize (a : Roster) (C : Grid F) : Front.Data F :=
  ((count a,rowCount a),tab 0 (count a) (fun i => 2*(i/2)+1),
    rectangle (rowCount a) (count a) (entry a C),
    tab 0 (count a) (fun i => if isGate a i then 1 else 0))

variable [DecidableEq F]

end

/-! Entries of the computed basis and the transformed nonbasic columns. -/
theorem basic_spec (x : Input F) {J : Selection x.pairs} {S : Selection x.rows}
    (o : Order J S a) :
    block x.rows x.rows (basic x a) = base x.matrix o.basisOrder := by
  rw [basic,block_rect]
  ext i j
  obtain ⟨l,rfl⟩ := o.basisOrder.surjective j
  change basicCell x a i.val (o.basisOrder l).val = ground x.matrix (old _ _) i
  rw [old,Function.comp_apply,Equiv.symm_apply_apply]
  rcases l with ⟨k,b⟩|k
  · let t := 2*(o.pairs k).val + leg b
    change basicCell x a i.val t = x.2.1 i.val (2*k.val.val+leg b)
    have z := (o.pairs k).isLt
    have y : t < 2*a.1.1 ∧ t/2 = (o.pairs k).val ∧ t%2 = leg b := by
      cases b <;> simp [t,leg]; omega
    rw [basicCell,ite_eq_left y.1,y.2.1,o.atPair,y.2.2]
  · let t := 2*a.1.1+(o.units k).val
    change basicCell x a i.val t = Pi.basisFun F (Fin x.rows) k.val i
    rw [basicCell,ite_eq_right (show ¬ t < 2*a.1.1 by unfold t; omega),
      show t - 2*a.1.1 = (o.units k).val by unfold t; omega,o.atUnit]
    simp [Pi.single_apply,Fin.ext_iff]

theorem coords_spec [DecidableEq F] (x : Input F) {J : Selection x.pairs}
    {S : Selection x.rows} (o : Order J S a) (h : Completed x.matrix J S)
    (i : Fin x.rows) (j : Fin x.pairs) (b : Bool) :
    coords x a i.val (2*j.val+leg b) = chart x.matrix o.basisOrder i (j,b) := by
  obtain ⟨ok,inv⟩ := invert_spec x.rows (basic x a)
  rw [basic_spec x o] at ok inv
  have y := inv (ok.mpr (base_unit h o.basisOrder))
  have t : 2*j.val+leg b < x.rows+2*x.pairs := by cases b <;> simp [leg] <;> omega
  unfold coords wide
  rw [rectangle_in _ i.isLt t,chart,← y]
  rfl

end

/-! Arithmetic of the static scan layout. -/
section

def gate (a : Roster) (i : Fin (count a)) := isGate a i.val = true

theorem gate_small {i : ℕ} (h : isGate a i = true) : i < rowCount a := by
  simp [isGate] at h
  exact h.1.2

namespace Order
variable (o : Order J S a)

theorem gate_iff (x : End p S) : gate a (o.place x) ↔ dummy x := by
  rcases x with ⟨i|i,b⟩
  · simp only [gate,isGate,place_val,number,dummy,rowCount,Bool.and_eq_true,
      Bool.not_eq_true']
    split
    next h => have := (o.pairs ⟨i,h⟩).isLt; cases b <;> simp [leg]; omega
    next h => cases b <;> simp [leg]; omega
  · have := (o.units i).isLt
    cases b <;> simp [gate,isGate,place_val,number,dummy,rowCount,leg]; omega

theorem row_loc (l : LocalAxes J S) :
    (o.place (rowEnd p l)).val < rowCount a ∧
    isGate a (o.place (rowEnd p l)).val = false ∧
    realRow a (o.place (rowEnd p l)).val = (o.basisOrder l).val := by
  have y : isGate a (o.place (rowEnd p l)).val = false := by
    rw [← Bool.not_eq_true]
    change ¬gate a (o.place (rowEnd p l))
    rw [o.gate_iff]
    rcases l with ⟨i,b⟩|i <;> simp [rowEnd,realName,unitName,dummy]
  refine ⟨?_,y,?_⟩
  all_goals
    rcases l with ⟨i,b⟩|i
    · have := (o.pairs i).isLt
      cases b <;> simp [rowEnd,realName,place_val,number,i.property,rowCount,
        realRow,basisOrder,ix,leg] <;> omega
    · have := (o.units i).isLt
      simp [rowEnd,unitName,place_val,number,rowCount,realRow,basisOrder,ix,leg] <;> omega

theorem col_loc (i : Fin p) (h : i ∉ J) (b : Bool) :
    rowCount a ≤ (o.place (realName i b)).val ∧
    realCol a (o.place (realName i b)).val = 2*i.val+leg b := by
  let u := o.free ⟨i,mem_compl.mpr h⟩
  let t := (o.place (realName i b)).val
  have z : t = 2*(a.1.1+a.2.1.1+u.val)+leg b := by simp [t,realName,place_val,number,h,u]
  have y : rowCount a ≤ t ∧ (t-rowCount a)/2 = u.val ∧ t%2 = leg b := by
    unfold rowCount
    cases b <;> simp [leg] at z ⊢ <;> omega
  exact ⟨y.1,by change 2*a.2.2.2 ((t-rowCount a)/2)+t%2 = _; rw [y.2.1,y.2.2]; unfold u; rw [o.atFree]⟩

end Order

end

/-! A scan at the current completed basis detects exactly the
existence of a one-pair gain, including when the field has characteristic two. -/
section

namespace Order
variable (o : Order J S a)

theorem flat (C : Grid F) : Front.Flat (materialize a C) o.place := by
  refine ⟨rfl,Nat.le_add_right _ _,?_,?_,?_⟩
  · intro i j hi hj
    change i.val < rowCount a at hi
    change j.val < rowCount a at hj
    simp only [Front.edge,materialize,hi,↓reduceIte,rectangle_in _ hi j.isLt,entry,hj]
  · intro i h
    simp only [materialize,tab_in _ _ i.isLt] at h
    by_cases y : isGate a i.val
    · exact gate_small y
    · simp [y] at h
  · intro i
    simp only [materialize,tab_in _ _ (o.place i).isLt]
    simp only [place_val]
    rcases i with ⟨k,(_|_)⟩ <;> simp [leg]; omega

theorem gates (C : Grid F) : AllGates (o.flat C).family (gate a) := by
  refine ⟨fun i h j => ?_,fun i h => ?_,fun i h => ?_⟩
  · have y := gate_small h
    change Front.edge (materialize a C) i j = 0
    unfold gate at h
    simp only [Front.edge,materialize,y,↓reduceIte,rectangle_in _ y j.isLt,entry,h,ite_self]
  · unfold gate at h
    change (materialize a C).2.2.2 i = 1
    simp only [materialize,tab_in _ _ i.isLt,h,↓reduceIte]
  · unfold gate at h
    change (materialize a C).2.2.2 i = 0
    simp only [materialize,tab_in _ _ i.isLt,h,Bool.false_eq_true,↓reduceIte]

theorem physical [DecidableEq F] (x : Input F) {J : Selection x.pairs} {S : Selection x.rows}
    (u : Order J S a) (h : Completed x.matrix J S) :
    Physical x.matrix u.basisOrder (u.flat (coords x a)).hubs u.place (gate a) := by
  refine ⟨u.place.injective,(u.flat _).port,u.gate_iff,u.gates _,?_,?_,?_⟩
  · exact fun i k => (u.flat (coords x a)).zero _ _ (u.row_loc i).1 (u.row_loc k).1
  · intro i j vi vj b d
    have w := not_lt.mpr (u.col_loc i vi b).1
    have z := not_lt.mpr (u.col_loc j vj d).1
    change Front.edge (materialize a (coords x a)) _ _ = 0
    simp only [Front.edge,materialize,w,z,↓reduceIte]
  · intro l i vi b
    obtain ⟨m,y,t⟩ := u.row_loc l
    obtain ⟨z,q⟩ := u.col_loc i vi b
    change Front.edge (materialize a (coords x a)) _ _ = _
    simp only [Front.edge,materialize,m,↓reduceIte,rectangle_in _ m (u.place (realName i b)).isLt,
      entry,not_lt.mpr z,y,Bool.false_eq_true,t,q]
    exact coords_spec x u h _ _ _

end Order

variable [DecidableEq F] {x : State F}

end

end NR53.Ordinary
