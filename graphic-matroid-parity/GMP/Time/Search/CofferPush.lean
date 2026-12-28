import GMP.Time.Search.SupplyArrival

/-!
# A single checked insertion into all structures
-/

namespace GMP.Search.Coffer

open GMP.Cost GMP.Graphic Wire Wire.Locker

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {U W : City.Signal} {Z : City.State}
  {i j k c d r a b l : ℕ} {A : Tickets} {P : Batch} {hot : Bool}

abbrev Header := City.Settings × Mirror.Shape
abbrev Data (X : Type) := ℕ × City.Assets × Calendar.Data X
abbrev Load (X : Type) := (Header × Bool × City.Signal) × Data X

def header (E : District.Config) : Header := (E.a.settings,Mirror.shape E)

def fields (h : Header) : Frost.Fields :=
  ((h.2.1.1,h.2.2.2.2.2),h.2.2.1)

def data (E : District.Config) (B : District.Book) (V : Calendar.Clock X) : Data X :=
  (B.clock,E.a.assets B.Z.store,V.data)

def input (E : District.Config) (B : District.Book) (V : Calendar.Clock X)
    (hot : Bool) (U : City.Signal) : Load X :=
  ((header E,hot,U),data E B V)

def push (lib : Desk.Library X) (z : Load X) : Run (Data X) :=
  Cost.bind (City.fresh (Load X) Ticket z) fun x =>
  Cost.bind (City.fresh (Load X × Tickets) Lane x) fun y =>
  let t := y.1.1
  let u := t.1.2.2
  let v := (u.2.1,u.1.1,u.1.2.1)
  let key := (t.1.1.2,t.1.2.1,v)
  Cost.bind (Cost.add u.1.2.2.2 1) fun j =>
  Cost.bind (Cost.frame City.arrive
    ((j,key,t.2.2.2),(t.1.1.1,u),t.2.2.1,y.1.2,y.2)) fun w =>
  Cost.bind (Cost.frame (Calendar.upload lib)
    ((w.1.1,w.2.1),w.1.2.1,w.2.2,w.1.2.2)) fun p =>
  ret (p.1.1,p.1.2,p.2)

theorem tickets {X : Type} : Checked Bit (City.fresh (Load X) Ticket) :=
  City.fresh_checked (.scalar (by repeat' constructor))

theorem lanes {X : Type} : Checked Bit (City.fresh (Load X × Tickets) Lane) :=
  City.fresh_checked (.scalar lane_scalar)

theorem checked (lib : Desk.Library X) : Checked Bit (push lib) := by
  certify_cost [tickets (X:=X),lanes (X:=X),City.arrive_checked,Calendar.upload_checked lib]

end GMP.Search.Coffer

/-!
# Combining the relay and miniature-graph accounts
-/

namespace GMP.Search.Coffer

open GMP.Cost GMP.Graphic Wire Wire.Locker

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {U W : City.Signal} {Z : City.State}
  {i j k c d r a b l : ℕ} {A : Tickets} {P : Batch} {hot : Bool}

def wage (lib : Desk.Library X) (E : District.Config) := 2*Tide.rate lib E.slots E.depth

noncomputable def credit (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) :=
  Calendar.funds lib E B V + 6008000 * City.reserves E.a B.Z +
    wage lib E * City.ticketReserve E.a B.Z

def extra (E : District.Config) := 700000 + 124*E.a.lifts + 40*Time.width (Calendar.rooms E)

def price (lib : Desk.Library X) (E : District.Config) :=
  extra E + 6008000 * E.a.price + wage lib E * (4*E.a.steps*700000)

theorem charge (lib : Desk.Library X) (E : District.Config)
    (A : Tickets) (P : Batch) (hot : Bool) :
    Calendar.rate lib E A P hot + 12 ≤ extra E + 6008000*P.size + wage lib E*A.size := by
  unfold Calendar.rate Mirror.rate Facing.rate Facing.tax Transit.levy Calendar.tax extra wage
  rw [Nat.mul_assoc]
  split <;> omega

theorem pay (d₀ : i + City.bill E.a Z A P ≤ City.bill E.a B.Z #[] #[] + E.a.price)
    (t₀ : City.ticketReserve E.a Z + A.size ≤
      City.ticketReserve E.a B.Z+0+4*E.a.steps*700000)
    (e : Calendar.Insertion lib E B (B.push Z U A) V V' hot U A P j) :
    i+j+12 + credit lib E (B.push Z U A) V' ≤ price lib E + credit lib E B V := by
  simp only [City.bill,Array.size_empty,Nat.add_zero] at d₀
  rw [Nat.add_zero] at t₀
  have d := Nat.mul_le_mul_left 6008000 d₀
  have t := Nat.mul_le_mul_left (wage lib E) t₀
  simp only [Nat.mul_add] at d
  rw [Nat.mul_add,Nat.mul_add] at t
  have g := e.paid
  have h := charge lib E A P hot
  change i+j+12 + (Calendar.funds lib E (B.push Z U A) V' +
      6008000*City.reserves E.a Z + wage lib E*City.ticketReserve E.a Z) ≤ _
  unfold price credit
  omega

end GMP.Search.Coffer

/-!
# Executing, installing and charging one new signal
-/

namespace GMP.Search.Coffer

open GMP.Cost GMP.Graphic Wire Wire.Locker

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {U W : City.Signal} {Z : City.State}
  {i j k c d r a b l : ℕ} {A : Tickets} {P : Batch} {hot : Bool}

attribute [local irreducible] City.arrive Calendar.upload

theorem push_eq
    (a : City.arrive (E.a.request U B.Z #[] #[]) = (E.a.scene Z.store A P,i))
    (b : Calendar.upload lib (Calendar.fill E hot V U A P) = (V'.data,j)) :
    push lib (input E B V hot U) = (data E (B.push Z U A) V',i+j+12) := by
  simp only [City.Station.request,City.Station.scene] at a
  simp only [Calendar.fill,Mirror.name,District.point,District.raw,City.Signal.id] at b
  simp only [push,input,header,data,Cost.bind,City.fresh,Cost.frame,Cost.newArray,Cost.add,
    ret,a,b,District.Book.push,City.Signal.time]
  congr 1
  omega

structure Installation (lib : Desk.Library X) (E : District.Config)
    (B B' : District.Book) (V V' : Calendar.Clock X) (hot : Bool) (U : City.Signal)
    (c : ℕ) : Prop where
  ok : Calendar.OK lib E B' V'
  day : V'.d = V.d
  same : V'.x = V.x
  low : V'.C.L = V.C.L
  idle : hot = true → V.quiet → V'.quiet
  present : B'.U = City.post B.U U
  clock : B'.clock = B.clock+1
  paid : c + credit lib E B' V' ≤ price lib E + credit lib E B V

theorem spec (w : Calendar.OK lib E B V) (r : Calendar.ReleaseAt E B V U hot) :
    ∃ B' V' c, push lib (input E B V hot U) = (data E B' V',c) ∧
      Installation lib E B B' V V' hot U c := by
  have start := w.book.names
  have date : City.Dated E.a B.Z U.time := r.fresh.when.symm ▸ w.book.date
  obtain ⟨Z,A,P,i,a,e,d,t⟩ := City.arrive_dual start.env r.fresh.legal start.stable date #[] #[]
  obtain ⟨V',j,b,s⟩ := Calendar.upload_spec w r e
  refine ⟨_,_,_,push_eq a b,s.ok,s.day,s.cursor,?_,s.quiet,rfl,?_,pay d t s⟩
  · rw [s.marks,Chill.low]
  exact congrArg Nat.succ r.fresh.when

end GMP.Search.Coffer

