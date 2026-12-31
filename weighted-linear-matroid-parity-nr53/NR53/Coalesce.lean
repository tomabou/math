import NR53.GatherCost
import NR53.SumCode

/-! Combining parallel cuts on the retained axes. The first axis orients
each cut independently. A separate membership bit distinguishes active
edges so that a representative of an active edge is active as well. -/
set_option autoImplicit false
namespace NR53.Phase
open Matrix Finset Locations
variable (m : ℕ) (t : TreeData)

def signature (j i : ℕ) : Bool :=
  if j < m then t.2.2.1 i j ^^ t.2.2.1 i 0 else decide (0 < t.2.2.2 i)

def tags := Refine.classes t.1 (signature m t) (m+1)

def route (i : Fin t.1) : Fin t.1 :=
  ⟨tags m t i.val,Refine.bounded _ _ i.isLt⟩

def reroute (l : ℕ) (t : TreeData) : TreeData :=
  let a := tags l t
  (t.1,t.2.1,t.2.2.1,tab 0 t.1 (fun j =>
    totalN t.1 (fun i => if a i = j then t.2.2.2 i else 0)))

theorem reroute_spec : readTree m (reroute m t) = (readTree m t).fold (route m t) := by
  simp only [readTree,reroute,Prices.fold]
  congr 1
  funext j
  rw [tab_in _ _ j.isLt,piece,sum_filter]
  simp only [totalN,Fin.ext_iff,route]

theorem anchored (j : Fin m) (i : Fin t.1) :
    signature m t j.val i.val ↔ sep (readTree m t) j ⟨0,Nat.zero_lt_of_lt j.isLt⟩ i := by
  simp only [signature,ite_eq_left j.isLt,sep,readTree,mem_filter,mem_univ,true_and]
  cases t.2.2.1 i.val j.val <;> cases t.2.2.1 i.val 0 <;> decide

theorem compare (x y : Fin m) (i : Fin t.1) :
    sep (readTree m t) x y i ↔
      signature m t x.val i.val ≠ signature m t y.val i.val := by
  simp only [signature,ite_eq_left x.isLt,ite_eq_left y.isLt,sep,readTree,mem_filter,mem_univ,true_and]
  cases t.2.2.1 i.val x.val <;> cases t.2.2.1 i.val y.val <;>
    cases t.2.2.1 i.val 0 <;> decide

theorem active (i : Fin t.1) : signature m t m i.val ↔ i ∈ (readTree m t).live := by
  simp [signature,readTree]

theorem represented (i : Fin t.1) (j : ℕ) (h : j < m+1) :
    signature m t j (route m t i).val = signature m t j i.val :=
  Refine.represents _ i.isLt _ _ h

theorem respects : (readTree m t).Respects univ (route m t) where
  stays i hi := by
    rw [← active,represented _ _ _ _ (by omega)]
    exact (active _ _ _).mpr hi
  cuts i _ x _ y _ := by
    rw [compare,compare,represented _ _ _ _ (by omega),represented _ _ _ _ (by omega)]

theorem simple : ((readTree m t).fold (route m t)).Simple univ := by
  intro i hi j hj s
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ((readTree m t).fold_live _ hi)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ((readTree m t).fold_live _ hj)
  apply Fin.ext
  apply Refine.same (signature m t) a.isLt b.isLt (m+1)
  intro k hk
  by_cases u : k < m
  · let x : Fin m := ⟨k,u⟩
    let y : Fin m := ⟨0,by omega⟩
    have left := (respects m t).cuts a ha x (mem_univ _) y (mem_univ _)
    have right := (respects m t).cuts b hb x (mem_univ _) y (mem_univ _)
    have eq : sep (readTree m t) x y a ↔ sep (readTree m t) x y b :=
      (left.trans (s x (mem_univ _) y (mem_univ _))).trans right.symm
    exact Bool.eq_iff_iff.mpr (((anchored m t x a).trans eq).trans (anchored m t x b).symm)
  · rw [show k = m by omega,(active _ _ _).mpr ha,(active _ _ _).mpr hb]

end NR53.Phase
