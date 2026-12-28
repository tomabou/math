import GMP.Time.Search.StallGrow

/-!
# The immutable membership lists and their sparse activation flags
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

structure Index where
  flags : Sparse
  rows : Sheet Pair

structure Duo where
  high : Index
  low : Index

abbrev Tray := Sparse × Bags Pair
abbrev PairData := Tray × Tray

def Index.data (B : Index) : Tray := (B.flags,B.rows.data)
def Duo.data (T : Duo) : PairData := (T.high.data,T.low.data)
def Index.value (m : ℕ) (B : Index) := credit m B.rows B.flags
def Duo.value (m : ℕ) (T : Duo) := T.high.value m + T.low.value m

structure Table (m n : ℕ) (v w : Bool) (L : List Ticket) (E : ℕ → Prop)
    (B : Index) : Prop where
  width : B.flags.size = m
  active : ∀ y, E y ↔ B.flags.value y ≠ 0
  ready : Hub.Ready B.rows m
  unique : ∀ y, (B.rows.rows y).Nodup
  members : ∀ y, Copies n L v w y (B.rows.rows y)

structure Good (m n : ℕ) (v : Bool) (L : List Ticket) (C : Marks) (T : Duo) : Prop where
  high : Table m n v true L C.H T.high
  low : Table m n v false L C.L T.low

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

theorem Table.simple (e : Table m n v w L E B) (o : Order b m k n L)
    (p : y ≠ 0) : Chime.Simple (B.rows.rows y) := by
  apply (e.unique y).map_on
  rintro ⟨g,i⟩ h ⟨g',j⟩ h' d
  change g = g' at d
  subst g'
  rw [(e.members y).located o p h |>.mp h']

def Index.initial (m : ℕ) : Index := ⟨(Sparse.reserve m).1,Hub.initial (0,0) m⟩
def Duo.initial (m : ℕ) : Duo := ⟨Index.initial m,Index.initial m⟩
def empty : Marks := ⟨fun _ => False,fun _ => False⟩

theorem initial_table (m n : ℕ) (v w : Bool) :
    Table m n v w [] (fun _ => False) (Index.initial m) := by
  refine ⟨rfl,fun _ => iff_of_false id (fun h => h rfl),ready_initial ..,fun _ => .nil,?_⟩
  intro y g i
  simp [Spot,lane,Index.initial,Hub.initial]

theorem initial_good (m n : ℕ) (v : Bool) :
    Good m n v [] empty (Duo.initial m) :=
  ⟨initial_table ..,initial_table ..⟩

theorem initial_value (m : ℕ) : (Duo.initial m).value m = 0 := by
  simp [Duo.value,Duo.initial,Index.value,credit,owing,Index.initial,Hub.initial]

end GMP.Search.Muster

/-!
# Appending a new scalar slot number to its one role list
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def Index.save (B : Index) (y g i : ℕ) :=
  {B with rows := B.rows.put y (g,i)}

def Duo.save (T : Duo) (w : Bool) (y g i : ℕ) :=
  if w then {T with high := T.high.save y g i} else {T with low := T.low.save y g i}

theorem copy_add (d : Code k n g v L q) (r : g = row n t) :
    (∃ s, Spot n (L++[t]) i j s ∧ role v s = w ∧ key s = y) ↔
      (∃ s, Spot n L i j s ∧ role v s = w ∧ key s = y) ∨
      (i = g ∧ j = q.b.n ∧ role v t = w ∧ key t = y) := by
  constructor
  · rintro ⟨s,m,h⟩
    by_cases e : i = g
    · subst i
      rcases d.cases r m with x|⟨rfl,rfl⟩
      · exact .inl ⟨_,x,h⟩
      exact .inr ⟨rfl,rfl,h⟩
    rw [Spot,lane_other _ (r ▸ e : i ≠ row n t)] at m
    exact .inl ⟨_,m,h⟩
  rintro (⟨s,m,h⟩|⟨rfl,rfl,h⟩)
  · exact ⟨_,m.append _,h⟩
  exact ⟨_,d.site r,h⟩

theorem Table.stay (e : Table m n v w L E B) (d : Code k n g v L q)
    (r : g = row n t) (u : role v t ≠ w) : Table m n v w (L++[t]) E B := by
  refine ⟨e.width,e.active,e.ready,e.unique,?_⟩
  intro y i j
  rw [e.members y,copy_add d r]
  simp [u]

theorem Table.add (e : Table m n v w L E B) (d : Code k n g v L q)
    (r : g = row n t) (u : role v t = w) (p : key t < m) :
    Table m n v w (L++[t]) E (B.save (key t) g q.b.n) := by
  refine ⟨e.width,e.active,e.ready.put p _,?_,?_⟩
  · intro y
    change (cons B.rows.rows (key t) (g,q.b.n) y).Nodup
    by_cases f : key t = y
    · subst y
      rw [cons_now,List.nodup_cons]
      refine ⟨?_,e.unique _⟩
      intro h
      obtain ⟨_,s,_⟩ := (e.members _ _ _).mp h
      exact lt_irrefl _ (d.lt s)
    rw [cons_other _ _ f]
    exact e.unique _
  intro y i j
  rw [copy_add d r]
  change (i,j) ∈ cons B.rows.rows (key t) (g,q.b.n) y ↔ _
  by_cases f : key t = y
  · subst y
    rw [cons_now,List.mem_cons,e.members]
    rw [or_comm]
    simp only [Prod.mk.injEq,u,and_true]
  rw [cons_other _ _ f,e.members]
  simp [f]

end GMP.Search.Muster

/-!
# Paid insertion into both orientations of the membership index
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def save (z : PairData × Bool × ℕ × Pair) : Run PairData :=
  branch (ret z.2.1)
    (fun _ => Cost.bind (Cost.frame Pouch.put ((z.1.1.1,z.1.2),z.1.1.2,z.2.2))
      fun a => ret ((a.1.1,a.2),a.1.2))
    (fun _ => Cost.bind (Cost.frame Pouch.put ((z.1.1,z.1.2.1),z.1.2.2,z.2.2))
      fun a => ret (a.1.1,a.1.2,a.2))

theorem save_checked : Checked Bit save := by
  certify_cost [Pouch.put_checked (.pair .index .index)]

theorem save_spec (e : Good m n v L C T) (d : Code k n g v L q)
    (r : g = row n t) (p : key t < m) :
    let T' := T.save (role v t) (key t) g q.b.n
    save (T.data,role v t,key t,g,q.b.n) = (T'.data,134) ∧
      Good m n v (L++[t]) C T' ∧ T'.value m ≤ T.value m + 1 := by
  dsimp only
  cases u : role v t
  · refine ⟨?_,⟨e.high.stay d r (by simp [u]),e.low.add d r u p⟩,?_⟩
    · simp only [save,Duo.data,Index.data,branch,ret,Bool.false_eq_true,ite_false,
        Cost.bind,Cost.frame,Hub.put_spec e.low.ready p,Duo.save,Index.save]
    have z := credit_put p T.low.rows T.low.flags (g,q.b.n)
    simp only [Duo.value,Duo.save,Index.save,Index.value,Bool.false_eq_true,ite_false]
    omega
  refine ⟨?_,⟨e.high.add d r u p,e.low.stay d r (by simp [u])⟩,?_⟩
  · simp only [save,Duo.data,Index.data,branch,ret,ite_true,
      Cost.bind,Cost.frame,Hub.put_spec e.high.ready p,Duo.save,Index.save]
  have z := credit_put p T.high.rows T.high.flags (g,q.b.n)
  simp only [Duo.value,Duo.save,Index.save,Index.value,ite_true]
  omega

end GMP.Search.Muster

/-!
# One first-mark poll consumes the credit of its complete list
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def Index.set (B : Index) (y : ℕ) := {B with flags := Hub.update B.flags y 1}

def nothing (z : Tray) : Run (Tray × Array Pair) := Cost.extend z 0 (0,0)

theorem nothing_checked : Checked Bit nothing := by certify_cost

def poll (z : Tray × ℕ) : Run (Tray × Array Pair) :=
  Cost.bind (Sparse.probe (z.1.1,z.2)) fun p =>
  Cost.branch (Cost.eq p 0)
    (fun _ =>
      Cost.bind (Cost.frame Sparse.setAt ((z.1.2,z.2),z.1.1,z.2,1)) fun u =>
      Cost.bind (Cost.frame (Pouch.readAll (0,0)) (u.2,u.1)) fun a =>
      ret ((a.1,a.2.1),a.2.2))
    (fun _ => nothing z.1)

theorem poll_checked : Checked Bit poll := by
  certify_cost [nothing_checked,Sparse.probe_checked (F:=Bit),Sparse.setAt_checked (F:=Bit),
    Pouch.readAll_checked (0,0) (.pair .index .index)]

theorem Table.set (e : Table m n v w L E B) (p : y < m) :
    Table m n v w L (Mini.openR E y) (B.set y) := by
  refine ⟨(update_size ..).trans e.width,?_,e.ready,e.unique,e.members⟩
  intro j
  have h := p.trans_eq e.width.symm
  change E j ∨ j = y ↔ (Hub.update _ y 1).value j ≠ 0
  by_cases a : y = j
  · subst j
    rw [update_at h]
    simp
  rw [update_other h 1 a,e.active,or_iff_left (Ne.symm a)]

theorem poll_wake (e : Table m n v w L E B) (p : y < m) (f : ¬E y) :
    poll (B.data,y) = (((B.set y).data,(B.rows.rows y).toArray),119+9*(B.rows.rows y).length) ∧
      (B.set y).value m + (B.rows.rows y).length = B.value m := by
  have a := p.trans_eq e.width.symm
  have r : B.flags.value y = 0 := by simpa [e.active] using f
  refine ⟨?_,credit_paid p e.width r (Nat.zero_lt_succ _) B.rows⟩
  simp only [poll,Index.data,Index.set,Cost.bind,Sparse.probe_eq,r,Cost.eq,decide_true,
    Cost.branch,ite_true,Cost.frame,Hub.set_eq a,Pouch.readAll_spec (0,0) e.ready.lists p,
    ret,Prod.mk.injEq,true_and]
  omega

theorem poll_done (e : Table m n v w L E B) (f : E y) :
    poll (B.data,y) = ((B.data,#[]),28) := by
  have r := (e.active y).mp f
  simp only [poll,Index.data,Cost.bind,Sparse.probe_eq,Cost.eq,r,decide_false,Cost.branch,
    Bool.false_eq_true,ite_false,nothing,Cost.extend,Cost.alloc,Array.replicate_zero]

end GMP.Search.Muster

/-!
# The two role polls, with no duplicate graph identifier
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def first (z : PairData × ℕ) : Run (PairData × Array Pair) :=
  Cost.bind (Cost.frame poll (z.1.2,z.1.1,z.2)) fun r => ret ((r.2.1,r.1),r.2.2)

def last (z : PairData × ℕ) : Run (PairData × Array Pair) :=
  Cost.bind (Cost.frame poll (z.1.1,z.1.2,z.2)) fun r => ret ((r.1,r.2.1),r.2.2)

theorem first_checked : Checked Bit first := by certify_cost [poll_checked]
theorem last_checked : Checked Bit last := by certify_cost [poll_checked]

def Chosen (n : ℕ) (L : List Ticket) (v : Bool) (C : Marks) (y : ℕ) (l : List Pair) :=
  (¬C.H y ∧ Copies n L v true y l) ∨ C.H y ∧ l = []

theorem same (h : C.H y) : C.set true y = C := by
  have e : Mini.openR C.H y = C.H := by
    ext i
    exact ⟨fun e => e.elim id (fun p => p ▸ h),Or.inl⟩
  rw [Marks.set,ite_eq_left rfl,e]

attribute [local irreducible] poll

theorem first_spec (e : Good m n v L C T) (o : Order b m k n L)
    (p : y ≠ 0) (f : y < m) :
    ∃ T' U c, first (T.data,y) = ((T'.data,U),c) ∧
      Good m n v L (C.set true y) T' ∧ Chosen n L v C y U.toList ∧ Chime.Simple U.toList ∧
      T'.value m + U.size = T.value m ∧ c ≤ 120+9*U.size := by
  by_cases h : C.H y
  · refine ⟨T,#[],29,?_,(same h).symm ▸ e,.inr ⟨h,rfl⟩,List.nodup_nil,by simp,by simp⟩
    simp only [first,Duo.data,Cost.bind,Cost.frame,poll_done e.high h,ret]
  obtain ⟨w,t⟩ := poll_wake e.high f h
  let A := T.high.rows.rows y
  refine ⟨⟨T.high.set y,T.low⟩,A.toArray,120+9*A.length,?_,⟨e.high.set f,e.low⟩,
    .inl ⟨h,?_⟩,?_,?_,by simp⟩
  · simp only [first,Duo.data,Cost.bind,Cost.frame,w,ret,A,Prod.mk.injEq,true_and]
    omega
  · rw [List.toList_toArray]
    exact e.high.members _
  · rw [List.toList_toArray]
    exact e.high.simple o p
  simp only [Duo.value,List.size_toArray,A]
  omega

theorem last_spec (e : Good m n v L C T) (o : Order b m k n L)
    (p : y ≠ 0) (f : y < m) (h : ¬ C.L y) :
    ∃ T' U c, last (T.data,y) = ((T'.data,U),c) ∧
      Good m n v L (C.set false y) T' ∧ Copies n L v false y U.toList ∧ Chime.Simple U.toList ∧
      T'.value m + U.size = T.value m ∧ c ≤ 120+9*U.size := by
  obtain ⟨w,t⟩ := poll_wake e.low f h
  let A := T.low.rows.rows y
  refine ⟨⟨T.high,T.low.set y⟩,A.toArray,120+9*A.length,?_,⟨e.high,e.low.set f⟩,
    ?_,?_,?_,by simp⟩
  · simp only [last,Duo.data,Cost.bind,Cost.frame,w,ret,A,Prod.mk.injEq,true_and]
    omega
  · rw [List.toList_toArray]
    exact e.low.members _
  · rw [List.toList_toArray]
    exact e.low.simple o p
  simp only [Duo.value,List.size_toArray,A]
  omega

end GMP.Search.Muster

/-!
# Reading one ticket, its graph address, orientation and active bit
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def sign (z : Bool × Ticket) :=
  branch (ret z.1) (fun _ => Cost.neg z.2.2.1.2.1) (fun _ => ret z.2.2.1.2.1)
def address (z : ℕ × Ticket) :=
  Cost.bind (Cost.mul z.1 z.2.1.1) fun i => Cost.add i z.2.1.2
def mask (z : PairData × Bool × ℕ) :=
  branch (ret z.2.1) (fun _ => Sparse.probe (z.1.1.1,z.2.2))
    (fun _ => Sparse.probe (z.1.2.1,z.2.2))
def decode (z : Bool × ℕ × ℕ) :=
  branch (Cost.eq z.2.1 0) (fun _ => ret (false,z.1))
    (fun _ => branch (Cost.eq z.2.2 0) (fun _ => ret (false,false))
      (fun _ => ret (true,z.1)))

abbrev Input := PairData × (ℕ × ℕ × Bool) × Ticket
abbrev Fields := (Bool × ℕ × Pair) × Docket.Label

def inspect (z : Input) : Run Fields :=
  let t := z.2.2
  let a := z.2.1
  let k := t.2.2.2.2.1
  Cost.bind (address (a.1,t)) fun g =>
  Cost.bind (sign (a.2.2,t)) fun w =>
  Cost.bind (mask (z.1,w,k)) fun f =>
  Cost.bind (decode (w,k,f)) fun b =>
  ret ((w,k,g,t.2.1.1),(a.2.2,a.2.1,b),t.2.1.1,t.2.2)

theorem sign_expr : Expr Bit sign := by certify_cost
theorem address_expr : Expr Bit address := by certify_cost
theorem mask_expr : Expr Bit mask := by certify_cost [Sparse.probe_checked (F:=Bit)]
theorem decode_expr : Expr Bit decode := by certify_cost
theorem inspect_expr : Expr Bit inspect := by
  certify_cost [address_expr,sign_expr,mask_expr,decode_expr]

theorem sign_spec (v : Bool) (t : Ticket) :
    sign (v,t) = (role v t,if v then 2 else 1) := by
  cases v <;> simp [sign,role,src,Cost.neg,branch,ret]

theorem address_spec (n : ℕ) (t : Ticket) : address (n,t) = (row n t,3) := rfl

theorem mask_spec (e : Good m n v L C T) (w : Bool) (x : ℕ) :
    ∃ i, mask (T.data,w,x) = (i,25) ∧ (C.get w x ↔ i ≠ 0) := by
  cases w
  · exact ⟨_,rfl,e.low.active x⟩
  exact ⟨_,rfl,e.high.active x⟩

end GMP.Search.Muster

/-!
# Exact conversion to the mode code of the enrollment job
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

theorem decode_spec (c : C.get (role v t) (key t) ↔ i ≠ 0) :
    decode (role v t,key t,i) = ((choice v C t).data,if key t = 0 then 2 else 4) := by
  by_cases h : key t = 0
  · cases r : role v t <;>
      simp [decode,Stall.choice,Stall.target,Marks.lit,h,r,Cost.eq,branch,ret,Mode.data]
  have u : C.lit v t ↔ i ≠ 0 := (and_iff_right h).trans c
  by_cases d : i = 0 <;>
    simp [decode,Stall.choice,Stall.target,h,u,d,Cost.eq,branch,ret,Mode.data]

noncomputable def fields (n h : ℕ) (v : Bool) (C : Marks) (t : Ticket) : Fields :=
  ((role v t,key t,row n t,name t),label v h (name t) (sample t) (choice v C t))

attribute [local irreducible] sign address mask decode

theorem inspect_spec (e : Good m n v L C T) (h : ℕ) (t : Ticket) :
    ∃ j, inspect (T.data,(n,h,v),t) = (fields n h v C t,j) ∧ j ≤ 38 := by
  obtain ⟨i,r,a⟩ := mask_spec e (role v t) (key t)
  let f := if v then 2 else 1
  let z := if key t = 0 then 2 else 4
  refine ⟨3+(f+(25+(z+0+1)+1)+1)+1,?_,?_⟩
  · simp only [inspect,Cost.bind,address_spec,sign_spec]
    change (_,_)=_
    dsimp only [Guild.key,sample,Mini.key] at r
    have p := decode_spec (C:=C) (v:=v) (t:=t) a
    unfold Guild.key sample Mini.key at p
    rw [r,p]
    rfl
  dsimp only [f,z]
  split <;> split <;> omega

end GMP.Search.Muster

/-!
# Two initially dark scalar indices
-/

namespace GMP.Search.Muster

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall Pouch Hub
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Mini.Local.Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {B B' : Index} {T T' : Duo} {H : Sheet Pair} {z : Sparse} {U : Array Pair}

def begin (m : ℕ) : Run Tray :=
  Cost.bind (Cost.frame Sparse.reserve (m,m)) fun t =>
  Cost.frame (Pouch.empty (0,0)) (t.2,t.1)
def start (m : ℕ) : Run PairData :=
  Cost.bind (Cost.frame begin (m,m)) fun t => Cost.frame begin (t.2,t.1)

theorem begin_checked : Checked Bit begin := by
  certify_cost [Sparse.reserve_checked (F:=Bit),Pouch.empty_checked (0,0) (.pair .index .index)]
theorem start_checked : Checked Bit start := by certify_cost [begin_checked]

theorem start_eq (m : ℕ) : start m = ((Duo.initial m).data,45) := rfl

theorem Chosen.request (e : Chosen n L v C y l) (u : Stall.Known k n v C L Q)
    (o : Order b m k n L) (p : x < y) (w : ¬C.H y → OnTime n v C d y L) :
    Chime.Request (n*n) d x y Q l := by
  rcases e with ⟨a,b⟩|⟨_,rfl⟩
  · exact u.raise o b p a (w a)
  exact fun _ _ h => nomatch h

theorem Chosen.raised (e : Chosen n L v C y l) (u : Stall.Known k n v C L Q)
    (o : Order b m k n L) (p : y ≠ 0) (f : Chime.Raise Q Q' l)
    (g : Chime.Fixed Q Q' l) : Stall.Known k n v (C.set true y) L Q' := by
  rcases e with ⟨_,b⟩|⟨h,rfl⟩
  · exact u.high o p b f g
  rw [same h]
  intro i
  rw [g i (fun _ a => nomatch a)]
  exact u _

end GMP.Search.Muster

