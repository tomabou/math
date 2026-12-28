import GMP.Time.Search.RootIds

/-!
# The lower-side input permutation

Pass once over all labels on each side. The result is the exact
selected-first input permutation of the HI setup, with both endpoint
positions of a label in their original order.
-/

namespace GMP.Search.Change.InputList

open GMP.Graphic GMP.Cost UMP.HI Names Ordered.Input

abbrev Rows := Array Tree.Row
abbrev Frame := (ℕ × Bool × Rows) × Array ℕ

def agree (z : Bool × Bool) :=
  branch (ret z.1) (fun _ => ret z.2) (fun _ => Cost.neg z.2)

theorem agree_checked : Expr Bit agree := by certify_cost

theorem agree_eq (b c : Bool) : agree (b,c) = (decide (c=b),if b then 1 else 2) := by
  cases b <;> cases c <;> rfl

def step (z : ℕ × Frame) : Run Frame :=
  Cost.bind (Cost.mul 2 z.1) fun a =>
  Cost.bind (Cost.add a 1) fun i =>
  Cost.bind (Cost.read z.2.1.2.2 i Tree.blank) fun r =>
  branch (agree (z.2.1.2.1,r.1))
    (fun _ =>
      Cost.bind (Cost.add i 1) fun j =>
      Cost.bind (Cost.frame Cost.appendCell ((z.2.1,j),z.2.2,i)) fun s =>
      Cost.frame Cost.appendCell (s.1.1,s.2,s.1.2))
    (fun _ => ret z.2)

theorem step_checked : Checked Bit step := by certify_cost [agree_checked,Arena.push_checked]

def pass (z : Frame) := Cost.loop z.1.1 (fun i s => step (i,s)) z

theorem pass_checked : Checked Bit pass := by certify_cost [step_checked]

def build (z : ℕ × Rows) : Run (Rows × Array ℕ) :=
  Cost.bind (Cost.extend z 0 (0 : ℕ)) fun a =>
  Cost.bind (pass ((a.1.1,true,a.1.2),a.2)) fun b =>
  Cost.bind (pass ((b.1.1,false,b.1.2.2),b.2)) fun c =>
  ret (c.1.2.2,c.2)

theorem build_checked : Checked Bit build := by certify_cost [pass_checked]

def row (r : Rows) (b : Bool) (i : ℕ) : List ℕ :=
  if (Tree.row r (2*i+1)).1 = b then [2*i+1,2*i+1+1] else []

theorem step_spec (m : ℕ) (b : Bool) (r : Rows) (a : Array ℕ) (i : ℕ) :
    let u := step (i,(m,b,r),a)
    u.1.1 = (m,b,r) ∧ u.1.2.toList = a.toList ++ row r b i ∧ u.2 ≤ 20 := by
  cases b <;> cases e : (Tree.row r (2*i+1)).1 <;>
    simp only [step,Cost.mul,Cost.add,Cost.bind,Cost.read,branch,ret,Cost.frame,Cost.appendCell,
      row,Tree.row,agree_eq] at e ⊢ <;> simp [e]

theorem steps (m : ℕ) (b : Bool) (r : Rows) (a : Array ℕ) (l : ℕ) :
    let u := Cost.loop l (fun i s => step (i,s)) ((m,b,r),a)
    u.1.1 = (m,b,r) ∧ u.1.2.toList = a.toList ++ (List.range l).flatMap (row r b) ∧
      u.2 ≤ 1+22*l := by
  induction l with
  | zero => simp
  | succ j ih =>
    let prev := Cost.loop j (fun i s => step (i,s)) ((m,b,r),a)
    obtain ⟨eq,vals,charge⟩ := ih
    have head : prev.1 = ((m,b,r),prev.1.2) := Prod.ext eq rfl
    have old : prev.1.2.toList = _ := vals
    have prior : prev.2 ≤ _ := charge
    obtain ⟨t,v,tm⟩ := step_spec m b r prev.1.2 j
    dsimp only
    rw [Cost.loop_succ]
    change (step (j,prev.1)).1.1 = _ ∧ (step (j,prev.1)).1.2.toList = _ ∧
      prev.2 + (step (j,prev.1)).2 + 2 ≤ _
    rw [head,t,v,old,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
    exact ⟨rfl,rfl,by omega⟩

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {r : Rows}

def endpoints (i : Fin m) := [2*i.val+1,2*i.val+1+1]

theorem list_pass (h : Tree.Chart G s r) (b : Bool) :
    (List.range m).flatMap (row r b) =
      (UMP.Candidates.labels (if b then s else sᶜ)).flatMap endpoints := by
  have idx : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem <;> simp
  rw [← idx]
  unfold UMP.Candidates.labels
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons i xs ih =>
    have e : 2*i.val+1 = Tree.inputId (i,false) := by simp [Tree.inputId]
    have read : (Tree.row r (2*i.val+1)).1 = decide (i ∈ s) := by
      rw [e]
      by_cases a : i ∈ s
      · rw [h.selected _ (Instance.mem_positions.mpr a),decide_eq_true a]
      rw [h.other _ (mt Instance.mem_positions.mp a),decide_eq_false a]
    cases b <;> by_cases a : i ∈ s <;> simp [row,read,a,ih,endpoints]

theorem list_eq (h : Tree.Chart G s r) :
    (List.range m).flatMap (row r true) ++ (List.range m).flatMap (row r false) =
      (config G.matrix s).input.map num := by
  rw [list_pass h,list_pass h]
  simp only [config,Reverse.setup,List.map_append,List.map_flatMap,List.flatMap_append,ite_true,
    Bool.false_eq_true,ite_false]
  rfl

theorem build_spec (h : Tree.Chart G s r) :
    let z := build (m,r)
    z.1.1 = r ∧ z.1.2.toList = (config G.matrix s).input.map num ∧ z.2 ≤ 6+44*m := by
  let b := pass ((m,true,r),#[])
  let c := pass ((m,false,r),b.1.2)
  obtain ⟨o,v,t⟩ := steps m true r #[] m
  obtain ⟨p,w,q⟩ := steps m false r b.1.2 m
  change b.1.1 = _ at o
  change b.1.2.toList = _ at v
  change b.2 ≤ _ at t
  change c.1.1 = _ at p
  change c.1.2.toList = _ at w
  change c.2 ≤ _ at q
  simp only [build,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,ret]
  change (pass ((b.1.1.1,false,b.1.1.2.2),b.1.2)).1.1.2.2 = _ ∧
    (pass ((b.1.1.1,false,b.1.1.2.2),b.1.2)).1.2.toList = _ ∧
      1 + 3*0 + (b.2+((pass ((b.1.1.1,false,b.1.1.2.2),b.1.2)).2+0+1)+1)+1 ≤ _
  rw [o]
  change c.1.1.2.2 = _ ∧ c.1.2.toList = _ ∧ 1 + 3*0 + (b.2+(c.2+0+1)+1)+1 ≤ _
  rw [p,w,v,Array.toList_empty,List.nil_append,list_eq h]
  exact ⟨rfl,rfl,by omega⟩

end GMP.Search.Change.InputList
