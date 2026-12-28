import GMP.Time.Search.CartUpper

/-!
# Opening and restoring the two physical shelves
-/

namespace GMP.Search.Cabin

open GMP.Cost Ordered Tolls

variable {A B K P : Type} {u : A} {v v' : B} {q q' : K} {o : P}
  {i i' j k r b c : ℕ} {D D' : Shelf GrowKey} {J J' : Shelf JoinKey}

abbrev Ticket (A B : Type) := A × ℕ × ℕ × ℕ × B
abbrev Store (A B : Type) := Ticket A B × Shelf GrowKey × Shelf JoinKey
abbrev Record (K A B : Type) := (ℕ × K) × Store A B
abbrev OmitLow (A B : Type) := Ticket A B × Shelf JoinKey
abbrev OmitHigh (A B : Type) := Ticket A B × Shelf GrowKey
abbrev Drawer (Z K C : Type) := Cost.Cursor ((ℕ × K) × C) Z

def pack (k : ℕ) (q : K) (u : A) (r b i : ℕ) (v : B) (D : Shelf GrowKey) (J : Shelf JoinKey) :
    Record K A B :=
  ((k,q),(u,r,b,i,v),D,J)

def offerLow (z : Record K A B) : Run (Drawer GrowKey K (OmitLow A B)) :=
  ret (((z.1,z.2.1,z.2.2.2),z.2.2.1.1),z.2.2.1.2)

def closeLow (z : Drawer GrowKey K (OmitLow A B)) : Run (Record K A B) :=
  ret (z.1.1.1,z.1.1.2.1,(z.1.2,z.2),z.1.1.2.2)

def offerHigh (z : Record K A B) : Run (Drawer JoinKey K (OmitHigh A B)) :=
  ret (((z.1,z.2.1,z.2.2.1),z.2.2.2.1),z.2.2.2.2)

def closeHigh (z : Drawer JoinKey K (OmitHigh A B)) : Run (Record K A B) :=
  ret (z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.1.2,z.2)

def release (z : Record K A B) : Run (A × K) := ret (z.2.1.1,z.1.2)

theorem checked_offerLow : Checked GMP.Graphic.Bit (offerLow (K:=K) (A:=A) (B:=B)) := by
  certify_cost

theorem checked_closeLow : Checked GMP.Graphic.Bit (closeLow (K:=K) (A:=A) (B:=B)) := by
  certify_cost

theorem checked_offerHigh : Checked GMP.Graphic.Bit (offerHigh (K:=K) (A:=A) (B:=B)) := by
  certify_cost

theorem checked_closeHigh : Checked GMP.Graphic.Bit (closeHigh (K:=K) (A:=A) (B:=B)) := by
  certify_cost

theorem checked_release : Checked GMP.Graphic.Bit (release (K:=K) (A:=A) (B:=B)) := by
  certify_cost

end GMP.Search.Cabin

/-!
# Starting both directions of a search day
-/

namespace GMP.Search.Cabin

open GMP.Cost Ordered Tolls

variable {A B K P : Type} {u : A} {v v' : B} {q q' : K} {o : P}
  {i i' j k r b c : ℕ} {D D' : Shelf GrowKey} {J J' : Shelf JoinKey}

abbrev Plain (K B : Type) := (ℕ × K) × B
abbrev Lower (K B : Type) := Plain K B × ℕ × Shelf GrowKey
abbrev Upper (K B : Type) := Plain K B × Shelf JoinKey

def enter (f : Plain K B → Run (Lower K B)) (x : ℕ × Record K A B) : Run (Record K A B) :=
  let z := x.2
  let a := z.2.1
  Cost.bind (Cost.frame f ((a.1,a.2.1,z.2.2.2),(x.1,z.1.2),a.2.2.2.2)) fun v =>
  ret (v.2.1.1,(v.1.1,v.1.2.1,1,v.2.2.1,v.2.1.2),v.2.2.2,v.1.2.2)

def bridge (f : ℕ × Plain K B → Run (Upper K B)) (z : Record K A B) : Run (Record K A B) :=
  let a := z.2.1
  Cost.bind (Cost.frame f ((a.1,a.2.1,z.2.2.1),a.2.1,z.1,a.2.2.2.2)) fun v =>
  ret (v.2.1.1,(v.1.1,v.1.2.1,2,0,v.2.1.2),v.1.2.2,v.2.2)

theorem checked_enter {f : Plain K B → Run (Lower K B)}
    (h : Checked GMP.Graphic.Bit f) : Checked GMP.Graphic.Bit (enter (A:=A) f) := by
  certify_cost

theorem checked_bridge {f : ℕ × Plain K B → Run (Upper K B)}
    (h : Checked GMP.Graphic.Bit f) : Checked GMP.Graphic.Bit (bridge (A:=A) f) := by
  certify_cost

theorem enter_eq {f : Plain K B → Run (Lower K B)}
    (h : f ((k,q),v) = ((((k,q),v'),i',D'),c)) :
    enter f (k,pack j q u r b i v D J) = (pack k q u r 1 i' v' D' J,c+1) := by
  simp only [enter,pack,Cost.bind,Cost.frame,ret,h,add_zero]

theorem bridge_eq {f : ℕ × Plain K B → Run (Upper K B)}
    (h : f (r,(k,q),v) = ((((k,q),v'),J'),c)) :
    bridge f (pack k q u r b i v D J) = (pack k q u r 2 0 v' D J',c+1) := by
  simp only [bridge,pack,Cost.bind,Cost.frame,ret,h,add_zero]

end GMP.Search.Cabin

/-!
# Resuming a phase with its changed core and old cursor
-/

namespace GMP.Search.Cabin

open GMP.Cost Ordered Tolls

variable {A B K P : Type} {u : A} {v v' : B} {q q' : K} {o : P}
  {i i' j k r b c : ℕ} {D D' : Shelf GrowKey} {J J' : Shelf JoinKey}

def updateLow (f : Lower K B × P → Run (Lower K B)) (x : Record K A B × P) : Run (Record K A B) :=
  let z := x.1
  let a := z.2.1
  Cost.bind (Cost.frame f
    ((a.1,a.2.1,z.2.2.2),((z.1,a.2.2.2.2),a.2.2.2.1,z.2.2.1),x.2)) fun v =>
  ret (v.2.1.1,(v.1.1,v.1.2.1,1,v.2.2.1,v.2.1.2),v.2.2.2,v.1.2.2)

def updateHigh (f : Upper K B × P → Run (Upper K B)) (x : Record K A B × P) : Run (Record K A B) :=
  let z := x.1
  let a := z.2.1
  Cost.bind (Cost.frame f ((a.1,a.2.1,z.2.2.1),((z.1,a.2.2.2.2),z.2.2.2),x.2)) fun v =>
  ret (v.2.1.1,(v.1.1,v.1.2.1,2,0,v.2.1.2),v.1.2.2,v.2.2)

theorem checked_updateLow {f : Lower K B × P → Run (Lower K B)}
    (h : Checked GMP.Graphic.Bit f) : Checked GMP.Graphic.Bit (updateLow (A:=A) f) := by
  certify_cost

theorem checked_updateHigh {f : Upper K B × P → Run (Upper K B)}
    (h : Checked GMP.Graphic.Bit f) : Checked GMP.Graphic.Bit (updateHigh (A:=A) f) := by
  certify_cost

theorem updateLow_eq {f : Lower K B × P → Run (Lower K B)}
    (h : f ((((k,q),v),i,D),o) = ((((k,q),v'),i',D'),c)) :
    updateLow f (pack k q u r b i v D J,o) = (pack k q u r 1 i' v' D' J,c+1) := by
  simp only [updateLow,pack,Cost.bind,Cost.frame,ret,h,add_zero]

theorem updateHigh_eq {f : Upper K B × P → Run (Upper K B)}
    (h : f ((((k,q),v),J),o) = ((((k,q),v'),J'),c)) :
    updateHigh f (pack k q u r b i v D J,o) = (pack k q u r 2 0 v' D J',c+1) := by
  simp only [updateHigh,pack,Cost.bind,Cost.frame,ret,h,add_zero]

end GMP.Search.Cabin

/-!
# Actual empty arrays for both not-yet-opened shelves
-/

namespace GMP.Search.Cabin

open GMP.Cost Ordered Tolls

variable {A B K P : Type} {u : A} {v v' : B} {q q' : K} {o : P}
  {i i' j k r b c : ℕ} {D D' : Shelf GrowKey} {J J' : Shelf JoinKey}

abbrev Supplies (K A B : Type) := A × ℕ × K × B

def seed (z : Supplies K A B) : Run (Record K A B) :=
  Cost.bind (City.fresh (Supplies K A B) GrowKey z) fun d =>
  Cost.bind (City.fresh (Supplies K A B × Array GrowKey) JoinKey d) fun q =>
  let a := q.1.1
  ret ((0,a.2.2.1),(a.1,a.2.1,0,0,a.2.2.2),(q.1.2,0),q.2,0)

theorem checked_seed : Checked GMP.Graphic.Bit (seed (K:=K) (A:=A) (B:=B)) := by
  certify_cost [
    (City.fresh_checked (.scalar Schedule.lower.scalar) :
      Checked GMP.Graphic.Bit (City.fresh (Supplies K A B) GrowKey)),
    (City.fresh_checked (.scalar Schedule.upper.scalar) :
      Checked GMP.Graphic.Bit (City.fresh (Supplies K A B × Array GrowKey) JoinKey))]

theorem seed_eq (u : A) (r : ℕ) (q : K) (v : B) :
    seed (u,r,q,v) = (pack 0 q u r 0 0 v (#[],0) (#[],0),8) := rfl

end GMP.Search.Cabin

