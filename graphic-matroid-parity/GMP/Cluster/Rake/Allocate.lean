import GMP.Cluster.Rake.Readback
import GMP.Cluster.Shape

/-!
# Initializing the mutable slots and the merge drafts

All unused draft cells are paid for. A completed table occupies fewer
than twice as many entries as the number of initial edges.
-/

namespace GMP.Cluster.Rake

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

abbrev Sizes := ℕ × ℕ × ℕ
abbrev Source := Comb.Data × Sizes

def shapeOf (d : Comb.Data) := Comb.shape d.1 d.2.1 d.2.2

def initialSlot (d : Comb.Data) (i : ℕ) : Run Stub :=
  Cost.bind (Cost.add i 1) fun x =>
  Cost.bind (Comb.readCell d x) fun cell =>
  Cost.bind (Cost.sub cell.left 1) fun l =>
  Cost.bind (Cost.sub cell.right 1) fun r =>
  branch (Cost.eq i 0) (fun _ => ret missing) (fun _ => ret (i,l,r))

def initialCode (d : Comb.Data) (i : ℕ) : Run Draft :=
  Cost.bind (Cost.add i 1) fun x =>
  Cost.bind (Comb.readCell d x) fun cell =>
  Cost.bind (Cost.sub cell.left 1) fun l =>
  Cost.bind (branch (Cost.eq i 1) (fun _ => ret 0) (fun _ => ret cell.parent)) fun top =>
  Cost.bind (branch (Cost.eq l 0) (fun _ => ret 0) (fun _ => ret x)) fun low =>
  ret (0,0,1,top,low)

def reserve (z : Source) : Run State :=
  Cost.bind (fill missing z.2.2.1 (initialSlot z.1)) fun arr =>
  Cost.bind (fill spare z.2.2.2 (initialCode z.1)) fun pool =>
  ret ((z.2.1,arr),pool)

def sizes (n : ℕ) : Run Sizes :=
  Cost.bind (Cost.mul 2 n) fun t =>
  Cost.bind (Cost.add t 1) fun m =>
  Cost.bind (Cost.add m 1) fun v =>
  Cost.bind (Cost.mul 2 m) fun cap =>
  ret (m,v,cap)

def allocate (d : Comb.Data) :=
  Cost.bind (sizes d.1) fun len => reserve (d,len)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readSlot : Reads F initialSlot := by
  unfold Reads initialSlot
  apply letExpr
  · certify_cost
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) Comb.readsCell
  certify_cost

theorem readCode : Reads F initialCode := by
  unfold Reads initialCode
  apply letExpr
  · certify_cost
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) Comb.readsCell
  certify_cost

theorem checkedReserve : Checked F (fun z => keep z (reserve z)) := by
  have rows := checkedFill (E := Source) (n := fun z => z.2.2.1)
    (d := fun _ => missing) (by certify_cost) (by certify_cost)
    ((readSlot (F := F)).focus (.fst .arg))
  have pool := checkedFill (E := Source × Array Stub) (n := fun z => z.1.2.2.2)
    (d := fun _ => spare) (by certify_cost) (by certify_cost)
    ((readCode (F := F)).focus (.fst (.fst .arg)))
  have mv : Move F (fun z : (Source × Array Stub) × Array Draft =>
      (z.1.1,(z.1.1.2.1,z.1.2),z.2)) := by certify_cost
  exact .pipe rows (.pipe pool (.value mv))

theorem checkedAllocate : Checked F (fun d => keep d (allocate d)) := by
  unfold allocate
  apply letKeep
  · certify_cost
  exact .output checkedReserve (.split .fst .arg)

end Syntax

theorem slot_value (d : Comb.Data) (i : ℕ) :
    (initialSlot d i).1 = (if i = 0 then missing else startSlot (shapeOf d) i) ∧
    (initialSlot d i).2 ≤ 45 := by
  obtain ⟨eq,cost⟩ := Comb.readCell_spec d (i+1)
  constructor
  · simp [initialSlot,Cost.bind,Cost.add,Cost.sub,branch,Cost.eq,ret,eq,
      shapeOf,startSlot,apply_ite Prod.fst]
  simp only [initialSlot,Cost.bind_cost,Cost.add,Cost.sub,branchCost,Cost.eq,ret,ite_self]
  omega

theorem code_value (d : Comb.Data) (i : ℕ) :
    (initialCode d i).1 = (singletonBook (shapeOf d) i).code ∧
    (initialCode d i).2 ≤ 47 := by
  obtain ⟨eq,cost⟩ := Comb.readCell_spec d (i+1)
  constructor
  · simp [initialCode,Cost.bind,Cost.add,Cost.sub,Cost.eq,branch,ret,eq,
      singletonBook,shapeOf,Page.code,leafLabel,startSlot,Stub.left,apply_ite Prod.fst]
    split <;> rename_i test <;> simp [test]
  simp only [initialCode,Cost.bind_cost,Cost.add,Cost.sub,Cost.eq,branchCost,ret,ite_self]
  omega

theorem sizes_eq (n : ℕ) : sizes n = ((2*n+1,2*n+1+1,2*(2*n+1)),8) := rfl

theorem reserve_spec (d : Comb.Data) (N : ℕ) :
    let z := reserve (d,N,N+1,2*N)
    Stored N N (start N (shapeOf d)) (singletonBook (shapeOf d)) z.1 ∧ z.2 ≤ 60+160*N := by
  obtain ⟨sz,get,price⟩ := fill_spec (g := initialSlot d) (n := N+1) missing
    (fun i _ => (slot_value d i).2)
  obtain ⟨sz',get',price'⟩ := fill_spec (g := initialCode d) (n := 2*N) spare
    (fun i _ => (code_value d i).2)
  simp only [reserve,Cost.bind,ret]
  refine ⟨⟨rfl,sz,sz',?_,?_⟩,by omega⟩
  · intro i
    unfold slot
    by_cases lt : i < N+1
    · rw [get _ lt,Option.getD_some,(slot_value d i).1]
      by_cases zero : i = 0
      · simp [start,missing,zero]
      rw [ite_eq_right zero,start_at _ ⟨by omega,by omega⟩]
    rw [Array.getElem?_eq_none (show (fill missing (N+1) (initialSlot d)).1.size ≤ i by omega),Option.getD_none,start,ite_eq_right (by omega)]
    rfl
  intro i hi
  unfold draft
  have low := hi.1
  have high := hi.2
  rw [get' _ (by omega),Option.getD_some,(code_value d i).1]

theorem allocate_spec (d : Comb.Data) :
    let n := d.1
    let z := allocate d
    Stored (2*n+1) (2*n+1) (start (2*n+1) (shapeOf d)) (singletonBook (shapeOf d)) z.1 ∧
      z.2 ≤ 229+320*n := by
  obtain ⟨h,c⟩ := reserve_spec d (2*d.1+1)
  simp only [allocate,Cost.bind,sizes_eq]
  exact ⟨h,by omega⟩

end GMP.Cluster.Rake
