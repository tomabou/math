import FastLDMI.DTree.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}
/-! # A principal pivot over a dynamically enumerated axis

This is the same compression, pivot and scatter as in AxisPivot.
Enumeration, forward indexing and reverse indexing are now obtained
from the supplied list. Both lookup tables are built afresh.
-/

open MM MM.Schur Blocking Blocking.AxisPivot
namespace Index
variable {n : ℕ} {g₀ : Kernels} {ε R T' C D : ℝ}
section
open Blocking.Emit

variable (a : Index V)
omit [Fintype V]

def rankAt (x : V) : Fin a.len :=
  ⟨(numberFrom a.list 0).value x,by
    rw [numberFrom_value _ _ _ (a.contains x),zero_add]
    exact List.idxOf_lt_length_iff.mpr (a.contains x)⟩

omit [DecidableEq V] in
theorem packedBound (i : Fin a.len) : i.val < (Seq.pack a.list).value.size := by
  have e := congrArg List.length (Seq.pack_spec a.list).1
  rw [Array.length_toList] at e
  rw [e]
  exact i.isLt

def columnAt (i : Fin a.len) : V := (Seq.pack a.list).value[i.val]'(packedBound a i)

omit [DecidableEq V] in
theorem columnAt_eq (i : Fin a.len) : columnAt a i = a.list.get i :=
  (Array.getElem?_eq_some_iff.mp (Seq.pack_get a.list i)).choose_spec

theorem rankAt_eq (x : V) : (rankAt a x).val = a.list.idxOf x := by
  simp [rankAt,numberFrom_value _ _ _ (a.contains x)]

def axisCode : Result (V ≃ Fin a.len) :=
  let p := numberFrom a.list 0
  let g₀ := Seq.pack a.list
  ⟨{
    toFun := fun x => ⟨p.value x,(rankAt a x).isLt⟩
    invFun := fun i => g₀.value[i.val]'(packedBound a i)
    left_inv := by
      intro x
      change columnAt a (rankAt a x) = x
      have h := List.idxOf_lt_length_iff.mpr (a.contains x)
      rw [columnAt_eq]
      have e : rankAt a x = ⟨_,h⟩ := Fin.ext (rankAt_eq a x)
      rw [e,List.idxOf_get h]
    right_inv := by
      intro i; change rankAt a (columnAt a i) = i; rw [columnAt_eq]; exact Fin.ext ((rankAt_eq a _).trans (List.get_idxOf a.nodup i))
    },1+2+p.cost+1+g₀.cost+2⟩

theorem axisCode_work : (axisCode a).cost ≤ 22+23*a.len := by
  simp only [axisCode,numberFrom_cost,(Seq.pack_spec a.list).2,Index.len]
  omega



end
def table (axis : Index V) (f : V → V → Result K) :=
  Index.fill axis (fun _ => 0) (fun i =>
    let y := Index.fill axis 0 (f i)
    (⟨y.value,1+1+3+y.cost⟩ : Result (V → K)))

omit [Fintype V] in
theorem table_spec (axis : Index V) (f : V → V → Result K) (A : LDMI.Mat V K) {k : ℕ}
    (a : ∀ i j, (f i j).value = A i j) (w : ∀ i j, (f i j).cost ≤ k) :
    (table axis f).value = A ∧ (table axis f).cost ≤ (20+k)*(axis.len+1)^2 := by
  have g₀ (i) := Index.fill_spec axis 0 (f i) (A i) (a i) (w i)
  let t (i : V) :=
    let y := Index.fill axis 0 (f i)
    (⟨y.value,1+1+3+y.cost⟩ : Result (V → K))
  have c (i) : (t i).cost ≤ 13+(7+k)*axis.len := by
    have := (g₀ i).2
    simp only [t]; omega
  obtain ⟨v,r⟩ := Index.fill_spec axis (fun _ => 0) t A (fun i => (g₀ i).1) c
  refine ⟨v,r.trans ?_⟩
  nlinarith [Nat.zero_le (k*(axis.len+1)^2)]

def write (axis : Index V) (e : V ≃ Fin n) (B : Sq K n) :=
  table axis (fun i j => ⟨B (e i) (e j),1+1+2⟩)

omit [Fintype V] in
theorem write_spec (axis : Index V) (e : V ≃ Fin n) (B : Sq K n) :
    (write axis e B).value = unpack e B ∧ (write axis e B).cost ≤ 24*(axis.len+1)^2 :=
  table_spec (k:=4) axis _ _ (fun _ _ => rfl) (fun _ _ => le_rfl)



section
variable [DecidableEq K]
def run (g₀ : Kernels) (axis : Index V) (A : LDMI.Mat V K) (s : Finset V) :=
  let e := axisCode axis
  let x := packRun e.value A
  let b := markRun e.value s
  let z := compressed g₀.wide g₀.menu b.value x.value
  let y := write axis e.value z.value.2
  (⟨(z.value.1,y.value),1+e.cost+2+x.cost+2+b.cost+2+4+z.cost+1+3+y.cost+1+2⟩ :
    Result (Bool × LDMI.Mat V K))


private theorem charge {a b m p r t k : ℕ} (e : 0 < ε) (x : a ≤ 22+23*m)
    (y : b ≤ 7*(m+1)^2) (z : p ≤ 3+5*m) (u : r ≤ 24*(m+1)^2)
    (h : (t:ℝ) ≤ factor C D ε * min (first (m+1) k ε) (second (m+1) k ε)) :
    ((1+a+2+b+2+p+2+4+t+1+3+r+1+2:ℕ):ℝ) ≤
      rate C D ε * min (first (m+1) k ε) (second (m+1) k ε) := by
  have q : 1+a+2+b+2+p+2+4+1+3+r+1+2 ≤ 100*(m+1)^2 := by nlinarith
  have hq : ((1+a+2+b+2+p+2+4+1+3+r+1+2:ℕ):ℝ) ≤
      100*min (first (m+1) k ε) (second (m+1) k ε) :=
    (show _ ≤ 100*((m+1:ℕ):ℝ)^2 from by exact_mod_cast q).trans
      (mul_le_mul_of_nonneg_left (minimum e) (by norm_num))
  push_cast at hq ⊢
  unfold rate
  linarith

theorem run_spec (h : Realizes g₀ ε R T' C D) (axis : Index V) (A : LDMI.Mat V K) (s : Finset V) :
    let v := run g₀ axis A s
    ResultOK A s v.value ∧
    (v.cost:ℝ) ≤ rate C D ε * min (first (axis.len+1) s.card ε)
      (second (axis.len+1) s.card ε) := by
  let e := (axisCode axis).value
  obtain ⟨p,k⟩ := pack_spec e A
  obtain ⟨a,b⟩ := mark_spec e s
  obtain ⟨_,z,t,u,v,w⟩ := h.pivot (pack e A) (mark e s)
  obtain ⟨x,l⟩ := write_spec axis e z.2
  rw [chosen,card_image_of_injective _ e.injective] at w
  have c := charge h.positive (axisCode_work axis) k b l w
  unfold compressedTask at u
  dsimp only at u
  dsimp only [run]
  rw [p,a,u]
  dsimp only
  rw [x]
  exact ⟨transfer v,c⟩


end

end Index

end
end FastLDMI.DTree
