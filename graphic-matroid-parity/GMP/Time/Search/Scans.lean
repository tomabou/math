import GMP.Time.Search.Height

/-!
# A flat array in level and slot order

This is a stable concatenation of the actual active lists, not
a scan of their Cartesian product with the whole name space.
-/

namespace GMP.Search.Frozen.Scans

open GMP.Graphic GMP.Cost Names Ordered.Input UMP.HI

abbrev Outer := (ℕ × Timeline.Table) × Array ℕ

def keep (z : ℕ × (((ℕ × ℕ) × (ℕ × Timeline.Table)) × Array ℕ)) :
    Run (((ℕ × ℕ) × (ℕ × Timeline.Table)) × Array ℕ) :=
  Cost.bind (Arena.atIndex (z.2.1.2.2.2,z.2.1.1.2,z.1)) fun x =>
  Cost.frame Cost.appendCell (z.2.1,z.2.2,x)

theorem keep_checked : Checked Bit keep := by
  certify_cost [Arena.read_checked,Arena.push_checked]

def level (z : ℕ × Outer) : Run Outer :=
  Cost.bind (Arena.sizeAt (z.2.1.2.2,z.1)) fun k =>
  Cost.bind (ret (((k,z.1),z.2.1),z.2.2)) fun a =>
  Cost.bind (Cost.loop a.1.1.1 (fun i w => keep (i,w)) a) fun u =>
  ret (u.1.2,u.2)

theorem level_checked : Checked Bit level := by certify_cost [Arena.size_checked,keep_checked]

def compile (z : Timeline.Table) : Run (Timeline.Table × Array ℕ) :=
  Cost.bind (Cost.size z.1) fun n =>
  Cost.bind (ret (n,z)) fun z =>
  Cost.bind (Cost.extend z 0 (0 : ℕ)) fun a =>
  Cost.bind (Cost.loop a.1.1 (fun i w => level (i,w)) a) fun u =>
  ret (u.1.2,u.2)

theorem compile_checked : Checked Bit compile := by certify_cost [level_checked]

variable {n m i j k : ℕ} {t : State (Node n m) Bit} {z : Timeline.Table}
  {v : VL (Node n m)} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

def order {V : Type} (v : VL V) (p : ℕ) := (List.range p).flatMap v.bucket

theorem order_succ {V : Type} (v : VL V) (p : ℕ) :
    order v (p+1) = order v p ++ v.bucket p := by simp [order,List.range_succ]

theorem order_mem {V : Type} (v : VL V) (p : ℕ) (x : V) :
    x ∈ order v p ↔ ∃ h < p, x ∈ v.bucket h := by simp [order]

theorem once {V : Type} {v : VL V} {part : V → Bool} (ok : v.Good part) (p : ℕ) :
    (order v p).Nodup := by
  induction p with
  | zero => simp [order]
  | succ p ih =>
    rw [order_succ]
    refine List.nodup_append.mpr ⟨ih,ok.nodup p,?_⟩
    rintro x a y b rfl
    obtain ⟨q,h,m⟩ := (order_mem _ _ _).mp a
    exact h.ne (ok.unique q p _ m b)

theorem covers (ok : valid A s t) (x : Node n m) :
    x ∈ order t.vl (Tree.capacity n m) ↔ t.Listed x := by
  rw [order_mem]
  refine ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,?_⟩
  rintro ⟨i,h⟩
  obtain ⟨lab,level⟩ := ok.1.1.places.slots _ _ h
  have lim := ((ok.2.2.1.simple x lab).filter (config A s).real).length_le_card
  rw [Names.width] at lim
  refine ⟨i,?_,h⟩
  rw [← level]
  unfold Tree.capacity Config.height Path.level Path.mass
  omega

theorem copied (a : Timeline.Stores z v) (N p : ℕ) (r : Array ℕ)
    (j : ℕ) (hj : j ≤ v.size p) :
    let init := (((v.size p,p),(N,z)),r)
    let u := Cost.loop j (fun i w => keep (i,w)) init
    u.1.1 = init.1 ∧ u.1.2.toList = r.toList ++ ((v.bucket p).take j).map num ∧
      u.2 = 1+12*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨eq,vals,bill⟩ := ih (by omega)
    let x := (v.bucket p)[j]'hj
    have hit : v.read p j = some x := List.getElem?_eq_getElem hj
    have take : (v.bucket p).take (j+1) = (v.bucket p).take j ++ [x] := by
      rw [List.take_add_one,show (v.bucket p)[j]? = some x from hit]
      rfl
    let init := (((v.size p,p),(N,z)),r)
    let before := Cost.loop j (fun i w => keep (i,w)) init
    have head : before.1.1 = init.1 := eq
    have total : before.2 = 1+12*j := bill
    have old : before.1.2.toList = r.toList ++ ((v.bucket p).take j).map num := vals
    dsimp only
    rw [Cost.loop_succ]
    change (keep (j,before.1)).1.1 = _ ∧ (keep (j,before.1)).1.2.toList = _ ∧
      before.2 + (keep (j,before.1)).2 + 2 = _
    simp only [keep,Cost.bind,Cost.frame,Arena.read_eq,Cost.appendCell,head,init,
      a.read hit,Array.toList_push,old,take,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,total]
    exact ⟨trivial,trivial,by omega⟩

theorem level_eq (a : Timeline.Stores z v) (N p : ℕ) (r : Array ℕ) :
    let u := level (p,(N,z),r)
    u.1.1 = (N,z) ∧ u.1.2.toList = r.toList ++ (v.bucket p).map num ∧
      u.2 = 6+12*(v.size p) := by
  obtain ⟨eq,vals,bill⟩ := copied a N p r _ le_rfl
  rw [show (v.bucket p).take (v.size p) = _ from List.take_length] at vals
  simp only [level,Cost.bind,Arena.size_eq,a.len,ret]
  exact ⟨congrArg Prod.snd eq,vals,by rw [bill]; omega⟩

end GMP.Search.Frozen.Scans
