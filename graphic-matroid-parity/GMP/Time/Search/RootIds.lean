import GMP.Time.Search.Side

/-!
# Initial source labels in increasing singleton order

The root bit is obtained from the computed graphic chart. No
fundamental matrix or list of active rows forms part of the input.
-/

namespace GMP.Search.Change.RootIds

open GMP.Graphic GMP.Cost UMP.HI Names Ordered.Input

abbrev Rows := Array Tree.Row
abbrev Frame := (ℕ × ℕ × Rows) × Roll.Data

def step (z : ℕ × Frame) : Run Frame :=
  Cost.bind (Cost.add z.2.1.2.1 z.1) fun x =>
  Cost.bind (Cost.add x 1) fun i =>
  Cost.bind (Cost.read z.2.1.2.2 i Tree.blank) fun r =>
  branch (ret r.1)
    (fun _ => Cost.frame Cost.appendCell (z.2.1,z.2.2,i,0,true))
    (fun _ => ret z.2)

theorem step_checked : Checked Bit step := by certify_cost [Roll.Lower.item_checked]

def build (a : (ℕ × ℕ) × Rows) : Run (Rows × Roll.Data) :=
  Cost.bind (Cost.mul 2 a.1.2) fun d =>
  Cost.bind (ret (a.1.1,d,a.2)) fun b =>
  Cost.bind (Cost.extend b 0 Roll.blank) fun z =>
  Cost.bind (Cost.loop z.1.1 (fun i s => step (i,s)) z) fun w =>
  ret (w.1.2.2,w.2)

theorem build_checked : Checked Bit build := by certify_cost [step_checked]

def key (m i : ℕ) := 2*m+i+1
def piece (m : ℕ) (r : Rows) (i : ℕ) : List Roll.Item :=
  if (Tree.row r (key m i)).1 then [(key m i,0,true)] else []

theorem step_spec (n m : ℕ) (r : Rows) (a : Roll.Data) (i : ℕ) :
    let u := step (i,(n,2*m,r),a)
    u.1.1 = (n,2*m,r) ∧ u.1.2.toList = a.toList ++ piece m r i ∧ u.2 ≤ 11 := by
  cases e : (Tree.row r (key m i)).1 <;>
    simp only [step,Cost.add,Cost.bind,Cost.read,branch,ret,Cost.frame,Cost.appendCell,
      piece,Tree.row,key] at e ⊢ <;> simp [e]

theorem steps (n m : ℕ) (r : Rows) (l : ℕ) :
    let z : Frame := ((n,2*m,r),#[])
    let u := Cost.loop l (fun i s => step (i,s)) z
    u.1.1 = (n,2*m,r) ∧ u.1.2.toList = (List.range l).flatMap (piece m r) ∧
      u.2 ≤ 1+13*l := by
  induction l with
  | zero => simp
  | succ j ih =>
    let prev := Cost.loop j (fun i s => step (i,s)) ((n,2*m,r),#[])
    obtain ⟨eq,vals,charge⟩ := ih
    have head : prev.1 = ((n,2*m,r),prev.1.2) := Prod.ext eq rfl
    have old : prev.1.2.toList = _ := vals
    have prior : prev.2 ≤ _ := charge
    obtain ⟨t,v,tm⟩ := step_spec n m r prev.1.2 j
    dsimp only
    rw [Cost.loop_succ]
    change (step (j,prev.1)).1.1 = _ ∧ (step (j,prev.1)).1.2.toList = _ ∧
      prev.2 + (step (j,prev.1)).2 + 2 ≤ _
    rw [head,t,v,old,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨rfl,rfl,by omega⟩

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {r : Rows}

theorem list_eq (h : Tree.Chart G s r) (hs : UMP.Independent G.matrix s) :
    (List.range n).flatMap (piece m r) = (Tags.roots (config G.matrix s)).toList := by
  have idx : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← idx]
  simp only [Tags.roots,Roll.encode,List.toList_toArray,config,Reverse.setup]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have id : key m x.val = Tree.rootId m x := rfl
    by_cases e : h.c x = x
    · have yes := (Roots.chart_active h hs x).mpr e
      simp only [List.map_cons,List.flatMap_cons,List.filter_cons,decide_eq_true yes,ite_true,
        piece,id,h.root _ e,List.cons_append,List.nil_append]
      rw [ih]
      rfl
    have no := mt (Roots.chart_active h hs x).mp e
    simp only [List.map_cons,List.flatMap_cons,List.filter_cons,decide_eq_false no,
      Bool.false_eq_true,ite_false,piece,id,h.inactive _ e,Tree.blank,List.nil_append]
    exact ih

theorem build_spec (h : Tree.Chart G s r) (hs : UMP.Independent G.matrix s) :
    let z := build ((n,m),r)
    z.1 = (r,Tags.roots (config G.matrix s)) ∧ z.2 ≤ 7+13*n := by
  obtain ⟨e,v,tm⟩ := steps n m r n
  rw [list_eq h hs] at v
  have eq := congrArg List.toArray v
  rw [Array.toArray_toList,Array.toArray_toList] at eq
  simp only [build,Cost.bind,Cost.mul,ret,Cost.extend,Cost.alloc,Array.replicate_zero,e,eq]
  exact ⟨trivial,by omega⟩

end GMP.Search.Change.RootIds
