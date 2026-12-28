import GMP.Time.Search.QuireReserve

/-!
# Computing a lower activation from its two scalar indices
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

abbrev Slot := Frost.Fields × Schedule.Clock × ℕ

def read (z : Slot) : Run Frost.Settings :=
  let E := z.1
  let k := z.2.1.1
  let q := z.2.1.2
  let i := z.2.2
  Cost.bind (Core.slot (q,k,i)) fun u =>
  Cost.bind (Frozen.side ((q.sizes,q.data.rows),u)) fun p =>
  Cost.bind (Cost.add E.1.2 u) fun id =>
  Cost.bind (Cost.mul E.2.1 k) fun r =>
  Cost.bind (Cost.add r i) fun j =>
  Cost.bind (Cost.add j 1) fun y =>
  ret (E,p,id,y)

theorem read_expr : Expr Bit read := by
  certify_cost [Core.slot_checked,Frozen.side_checked]

theorem read_spec (a : q.Ready G s t f) (h : Read t (atSlot k i) u)
    (E : District.Config) (c : ℕ) :
    ∃ j, read (Turns.fields E,(k,q),i) = (Frost.setup E (item E G s q.data.rows f
      (atSlot k i) u c),j) ∧ j ≤ 33 := by
  obtain ⟨T⟩ := a.directory.chart
  have w := a.header
  have sz : q.sizes = (n,m) := congrArg Prod.fst w
  have r : t.vl.read k i = some u := h
  have s₁ := a.slot_val k i
  rw [r] at s₁
  have s' : (Core.slot (q,k,i)).1 = num u := s₁
  obtain ⟨b,v⟩ := Frozen.side_eq n m q.data.rows (num u)
  have e := Core.slot_cost q k i
  refine ⟨_,Prod.ext ?_ rfl,?_⟩
  · simp only [read,Cost.bind,s',sz,b,Frozen.part_eq T,Cost.add,Cost.mul,ret]
    rfl
  simp only [read,Cost.bind,s',sz,Cost.add,Cost.mul,ret]
  omega

end GMP.Search.Morning

/-!
# Conditional loading of the next lower shelf
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

abbrev Table (X : Type) := Frost.Fields × Schedule.Clock × Calendar.Data X × ℕ × Shelf GrowKey

def count (s : Schedule.Clock) := Arena.sizeAt (s.2.data.slots.2,s.1)

def fuel (z : Table X) :=
  Cost.bind (count z.2.1) fun x => Cost.add x 1

def more (z : Table X) :=
  Cost.bind (count z.2.1) fun x => Cost.lt z.2.2.2.1 x

def load (lib : Desk.Library X) (z : Table X) : Run (Table X × Bool) :=
  Cost.bind (read (z.1,z.2.1,z.2.2.2.1)) fun r =>
  Cost.bind (Cost.add z.2.2.2.1 1) fun i =>
  Cost.bind (Cost.frame (Calendar.wake lib)
    ((z.1,z.2.1,i,r.2.2.2),r,z.2.2.1)) fun t =>
  Cost.bind (Cost.frame Judges.low
    ((t.1.1,t.2.1,t.1.2.2.1),t.1.1.1.2,(t.1.2.1,t.1.1.2.1,t.1.2.2.2),t.2.2)) fun v =>
  ret ((v.1.1,v.2.1.1,v.1.2.1,v.1.2.2,v.2.2,0),false)

def step (lib : Desk.Library X) (z : Table X) : Run (Table X × Bool) :=
  Cost.branch (Turns.live z.2.2.2.2)
    (fun _ => ret (z,true))
    (fun _ => Cost.branch (more z) (fun _ => load lib z) (fun _ => ret (z,true)))

def run (lib : Desk.Library X) := Cycle.run fuel (step lib)

theorem count_expr : Expr Bit count := by certify_cost [Arena.size_checked]
theorem fuel_expr : Expr Bit (fuel (X:=X)) := by certify_cost [count_expr]
theorem more_expr : Expr Bit (more (X:=X)) := by certify_cost [count_expr]

theorem load_checked (lib : Desk.Library X) : Checked Bit (load lib) := by
  certify_cost [read_expr,Calendar.wake_checked lib,Judges.low_checked]

theorem step_checked (lib : Desk.Library X) : Checked Bit (step lib) := by
  certify_cost [Turns.live_expr (K:=GrowKey),more_expr (X:=X),load_checked lib]

theorem checked (lib : Desk.Library X) : Checked Bit (run lib) :=
  Cycle.checked fuel_expr (step_checked lib)

end GMP.Search.Morning

/-!
# Exact bounds on the physical length query
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

abbrev State (X : Type) := Calendar.Clock X × ℕ × Shelf GrowKey

def encode (E : District.Config) (k : ℕ) (q : Change.Core) (z : State X) : Table X :=
  (Turns.fields E,(k,q),z.1.data,z.2)

theorem count_eq (a : q.Ready G s t f) (k : ℕ) :
    count (k,q) = (t.vl.size k,2) := by
  rw [count,Arena.size_eq]
  exact Prod.ext (a.directory.group.slots.len _) rfl

theorem fuel_eq (a : q.Ready G s t f) (k : ℕ) (E : District.Config) (z : State X) :
    fuel (encode E k q z) = (t.vl.size k+1,4) := by
  simp only [fuel,encode,Cost.bind,count_eq a,Cost.add]

theorem more_eq (a : q.Ready G s t f) (k : ℕ) (E : District.Config) (z : State X) :
    more (encode E k q z) = (decide (z.2.1 < t.vl.size k),4) := by
  simp only [more,encode,Cost.bind,count_eq a,Cost.lt]

attribute [local irreducible] load
theorem early (lib : Desk.Library X) (E : District.Config) (k : ℕ) (q : Change.Core)
    (V : Calendar.Clock X) (i : ℕ) (h : D.2 < D.1.size) :
    step lib (encode E k q (V,i,D)) = ((encode E k q (V,i,D),true),4) := by
  simp only [step,encode,Turns.live_eq,Cost.branch,ret,decide_eq_true h,ite_true]

end GMP.Search.Morning

/-!
# Exact branch equations for empty and restored Grow windows
-/

namespace GMP.Search.Morning

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

attribute [local irreducible] read Calendar.wake Judges.low

theorem load_eq {N : Array ℕ} {A : Array GrowKey}
    (D : Shelf GrowKey) (eq : E.bound = Tree.capacity n m)
    (d : read (Turns.fields E,(k,q),i) = (Frost.setup E U,h))
    (e : Calendar.wake lib (Frost.setup E U,V.data) = ((V'.data,N),c))
    (b : Judges.low (Tree.capacity n m,((k,q),E.pitch,District.raw U),N) =
      ((((k,q),E.pitch,District.raw U),A),j)) :
    load lib (encode E k q (V,i,D)) =
      ((encode E k q (V',i+1,A,0),false),h+c+j+5) := by
  have p : (Frost.setup E U).2.2.2 = District.raw U := rfl
  have q₀ : (Turns.fields E).1.2 = Tree.capacity n m := eq
  have r₀ : (Turns.fields E).2.1 = E.pitch := rfl
  simp only [load,encode,Cost.bind,d,Cost.add,Cost.frame,e,p,q₀,r₀,b,ret]
  congr 1
  omega

attribute [local irreducible] load

theorem finish (lib : Desk.Library X) (E : District.Config) (V : Calendar.Clock X)
    (a : q.Ready G s t f) (h : D.2 = D.1.size) (z : i = t.vl.size k) :
    step lib (encode E k q (V,i,D)) = ((encode E k q (V,i,D),true),9) := by
  rw [step,more_eq a]
  simp only [encode,Turns.live_eq,Cost.branch,ret,h,z,lt_self_iff_false,decide_false,
    Bool.false_eq_true,ite_false]

theorem next {A : Array GrowKey} (a : q.Ready G s t f) (h : D.2 = D.1.size)
    (z : i < t.vl.size k)
    (e : load lib (encode E k q (V,i,D)) = ((encode E k q (V',i+1,A,0),false),c)) :
    step lib (encode E k q (V,i,D)) = ((encode E k q (V',i+1,A,0),false),c+9) := by
  rw [step,more_eq a]
  simp only [Cost.branch,e,decide_eq_true z,ite_true]
  simp only [encode,Turns.live_eq,h,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false]
  congr 1
  omega

end GMP.Search.Morning

