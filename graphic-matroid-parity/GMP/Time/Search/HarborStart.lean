import GMP.Time.Search.ChimeLow

/-!
# Joining the due-event table to its sparse record store
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

structure World (X : Type) where
  rows : ℕ → Card
  file : Folio.File X
  dates : Hub.Sheet Token

abbrev Board (X : Type) := Folio.File X × Pouch.Bags Token
abbrev Payload := Array Post.Ticket

def World.data (B : World X) : Board X := (B.file,B.dates.data)

def Bounded (n K : ℕ) (Q : ℕ → Card) :=
  ∀ g < K, ∀ i < (Q g).b.n, 2*(Q g).b.height i < n

def Table (n K d : ℕ) (Q : ℕ → Card) (H : Hub.Sheet Token) :=
  Hub.Ready H n ∧ ∀ f, d < f → Sweep.Listed K f Q (H.rows f)

structure Ready (p : Library X) (k K n : ℕ) (v : Bool) (d x : ℕ)
    (J : Mini.Rel) (B : World X) : Prop where
  file : Folio.Good p k K v B.rows B.file
  side : Side K v B.rows
  bounded : Bounded n K B.rows
  calm : Calm K d x B.rows J
  table : Table n K d B.rows B.dates

def bond (p : Library X) := Sweep.rate p + 9
def rate (p : Library X) := bond p + 500

noncomputable def balance (p : Library X) (K n : ℕ) (B : World X) :=
  Folio.reserve K (17+rate p) B.rows + bond p*Pouch.mass n B.dates.rows

def NoMail : Mail := (#[],#[])

def Replies (K d : ℕ) (Q : ℕ → Card) (Y : Mini.Rel) (P : Payload) :=
  (∀ e, e ∈ P ↔ ∃ x y, Y x y ∧ e = sentNow d x y) ∧
    (∀ ⦃x y⦄, Y x y → Hall.Edge K Q d x y)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

theorem same_bound (h : Bounded n K Q) (e : Same Q R) : Bounded n K R := by
  intro g k
  obtain ⟨_,m⟩ := e g
  rw [m]
  exact h g k

theorem rise_bound (h : Bounded n K Q) (e : Chime.Raise Q R l)
    (s : Chime.Fixed Q R l) : Bounded n K R := by
  intro g k
  by_cases y : Chime.Absent g l
  · rw [s g y]
    exact h g k
  obtain ⟨i,m⟩ := not_forall.mp y
  obtain ⟨_,_,a⟩ := e _ _ (Classical.byContradiction m)
  rw [a]
  exact h g k

theorem lower_bound (h : Bounded n K Q) (e : Chime.Lower Q R l)
    (s : Chime.Fixed Q R l) : Bounded n K R := by
  intro g k
  by_cases y : Chime.Absent g l
  · rw [s g y]
    exact h g k
  obtain ⟨i,m⟩ := not_forall.mp y
  obtain ⟨_,_,a,_⟩ := e _ _ (Classical.byContradiction m)
  rw [a]
  exact h g k

theorem Bounded.date (h : Bounded n K Q) (u : g < K) (e : (Q g).b.edges i j) :
    (Q g).b.date i j < n := by
  have t := h _ u _ (((Q g).b.in_range e).1)
  have v : (Q g).b.height j < (Q g).b.height i := e.2.2.2.2.2
  change (Q g).b.height i + (Q g).b.height j < n
  omega

theorem Bounded.ticket (h : Bounded n K Q) (p : Folio.Good p k K v Q w)
    (e : Booked K Q d g i j) : d < n := by
  rw [← e.2.2]
  exact h.date e.1 (Hall.issued p e.1 _ _ e.2.1)

theorem replies (s : Span K d Q R Y NoMail M) : Replies K d R Y M.2 :=
  ⟨fun e => (s.appears e).trans (or_iff_right (by simp [NoMail])),s.legal⟩

end GMP.Search.Harbor

/-!
# Future buckets receive exactly the newly issued notices
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

def slot (t : Post.Ticket) : ℕ × Token := (t.1.1,t.1.2,t.2)
def put (z : ℕ × Post.Ticket) := ret (slot z.2)
def insert := Tray.load put ((0,0),(0,0))
def insertRows (H : Hub.Sheet Token) (M : Mail) :=
  Tray.loaded H slot M.1.toList
def sendOut (z : Book X × Pouch.Bags Token) :=
  Cost.bind (Cost.frame insert ((z.1.1,z.1.2.2),z.1.2.1,0,z.2)) fun y =>
  ret ((y.1.1,y.2.2.2),y.1.2)

theorem put_expr : Expr Bit put := by unfold put slot; certify_cost
theorem insert_checked : Checked Bit insert :=
  Tray.load_checked put_expr Sweep.scalar (.pair (.pair .index .index) (.pair .index .index)) _

theorem sendOut_checked : Checked Bit (sendOut (X:=X)) := by
  unfold sendOut; certify_cost [insert_checked]

theorem written (H : Hub.Sheet Token) (M : Mail) (f g i j : ℕ) :
    (g,i,j) ∈ (insertRows H M).rows f ↔ (g,i,j) ∈ H.rows f ∨ Due M f g i j := by
  rw [insertRows,Tray.loaded_array]
  refine or_congr Iff.rfl ⟨?_,fun e => ⟨_,e,rfl⟩⟩
  rintro ⟨⟨⟨x,y⟩,u,z⟩,m,w⟩
  simp only [slot,Prod.mk.injEq] at w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := w
  exact m

theorem Table.advance (h : Table n K d Q H) (z : d < f) (r : f < n) :
    Table n K f Q (H.reset f) := by
  refine ⟨h.1.reset r,?_⟩
  intro a b g i j
  rw [Tray.erased,and_iff_right b.ne]
  exact h.2 _ (z.trans b) g i j

theorem Table.write (h : Table n K d Q H) (z : Span K f Q R Y NoMail M)
    (m : Hub.Ready (insertRows H M) n) : Table n K d R (insertRows H M) := by
  refine ⟨m,?_⟩
  intro a b g i j
  rw [written,h.2 a b g i j]
  constructor
  · rintro (u|u)
    · exact z.prior u
    exact (z.sound u).resolve_left (by simp [Due,NoMail])
  exact fun u => z.booked u

theorem labels (h : Span K f Q R Y NoMail M) (t : Folio.Good p k K v R w)
    (b : Bounded n K R) :
    Tray.Labels put 0 slot n 0 M.1.toList := by
  refine ⟨fun _ _ => rfl,fun _ _ => le_rfl,?_⟩
  rintro ⟨⟨x,g⟩,i,j⟩ u
  have pr : Due M x g i j := by simpa [Due] using u
  exact b.ticket t ((h.sound pr).resolve_left (by simp [Due,NoMail]))

theorem send_spec (u : Table n K d Q H) (h : Span K f Q R Y NoMail M)
    (t : Folio.Good p k K v R w) (b : Bounded n K R) :
    ∃ z, sendOut ((w,M),H.data) = (((w,(insertRows H M).data),M.2),z) ∧
      Table n K d R (insertRows H M) ∧ Replies K f R Y M.2 ∧
      z ≤ 5+137*M.1.size ∧
      Pouch.mass n (insertRows H M).rows = Pouch.mass n H.rows+M.1.size := by
  obtain ⟨z,o,v,r,e⟩ := Tray.load_spec ((0,0),(0,0)) u.1 (labels h t b)
  change insert (M.1,0,H.data) = ((M.1,0,(insertRows H M).data),z) at o
  refine ⟨z+0+1,?_,u.write h v,replies h,by omega,r⟩
  simp only [sendOut,Cost.bind,Cost.frame,o,ret]

end GMP.Search.Harbor

/-!
# Opening and closing an empty transfer buffer
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

def buffer (z : Folio.File X) : Run (Book X) :=
  Cost.bind (Cost.extend z 0 ((0,0),(0,0))) fun a =>
  Cost.bind (Cost.extend a 0 ((0,0),(0,0))) fun b =>
  ret (b.1.1,b.1.2,b.2)

theorem buffer_checked : Checked Bit (buffer (X:=X)) := by certify_cost

theorem buffer_eq (w : Folio.File X) : buffer w = ((w,NoMail),4) := by
  simp only [buffer,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,ret,NoMail]

theorem price (Q : ℕ → Card) (h : Pouch.mass n (insertRows H M).rows =
    Pouch.mass n H.rows + M.1.size) (z : a ≤ 5+137*M.1.size) (p : Library X) (K : ℕ)
    (w : Folio.File X) :
    a + balance p K n ⟨Q,w,insertRows H M⟩ + 500*M.2.size ≤
      5 + bill K (rate p) Q M + bond p*Pouch.mass n H.rows := by
  have r : rate p*Press.length M =
      bond p*M.1.size + 500*M.1.size + (bond p*M.2.size + 500*M.2.size) := by
    rw [Press.length,Nat.mul_add,rate,Nat.add_mul,Nat.add_mul]
  change a + (Folio.reserve K _ Q + bond p*Pouch.mass n (insertRows H M).rows) + _ ≤ _
  rw [bill,h,r,Nat.mul_add]
  omega

theorem balance_eq (p : Library X) (K n : ℕ) (B : World X) :
    balance p K n B = bill K (rate p) B.rows NoMail + bond p*Pouch.mass n B.dates.rows := by
  simp [balance,bill,NoMail,Press.length]

theorem close (a : Folio.Good p k K v R w) (b : Side K v R) (c : Bounded n K R)
    (u : Calm K d x R I) (z : Table n K d Q H) (h : Span K f Q R Y NoMail M) :
    ∃ B' t, sendOut ((w,M),H.data) = ((B'.data,M.2),t) ∧
      Ready p k K n v d x I B' ∧ B'.rows = R ∧ B'.file = w ∧ Replies K f R Y M.2 ∧
      t + balance p K n B' + 500*M.2.size ≤ 5 + bill K (rate p) R M +
        bond p*Pouch.mass n H.rows := by
  obtain ⟨t,y,b₁,c₁,d₁,e₁⟩ := send_spec z h a c
  exact ⟨⟨R,w,insertRows H M⟩,t,y,⟨a,b,c,u,b₁⟩,rfl,rfl,c₁,price _ e₁ d₁ ..⟩

end GMP.Search.Harbor

/-!
# Opening the prepass of a complete orientation
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

attribute [local irreducible] buffer sendOut Sweep.both Chime.rise Chime.lower

def prepass (p : Library X) (z : Head × Board X) :=
  Cost.bind (Cost.frame (Pouch.drain (0,0,0)) ((z.1,z.2.1),z.2.2,z.1.2)) fun y =>
  Cost.bind (Cost.frame buffer ((y.2,y.1.1),y.1.2)) fun a =>
  Cost.bind (Cost.frame (Sweep.both p) (a.1.1.1,a.1.1.2,a.1.2,a.2)) fun w =>
  sendOut (w.2,w.1)

theorem prepass_checked (p : Library X) : Checked Bit (prepass p) := by
  unfold prepass
  certify_cost [Pouch.drain_checked (0,0,0) Sweep.scalar,buffer_checked (X:=X),
    Sweep.both_checked p,sendOut_checked (X:=X)]

theorem prepass_spec (s : Ready p k K n v d x J B)
    (w : d < f) (e : f < n) (t : Gap K d f B.rows) :
    ∃ B' Y P a, prepass p ((v,f),B.data) = ((B'.data,P),a) ∧
      Ready p k K n v f 0 (combine J Y) B' ∧ B'.file.1 = B.file.1 ∧
      Same B.rows B'.rows ∧ Replies K f B'.rows Y P ∧
      a + balance p K n B' + 500*P.size ≤ 115 + balance p K n B := by
  let A := (B.dates.rows f).toArray
  have listed : Listed K f B.rows A.toList := by
    rw [show A.toList = B.dates.rows f from List.toList_toArray]
    exact s.table.2 f w
  obtain ⟨w',R,Y,N,j,y,v₁,b',s',c',t',k'⟩ :=
    Sweep.both_spec s.file s.side w t s.calm listed (rate p) NoMail
  obtain ⟨B',l,o,q,m,h,r,fee⟩ := close b' (s'.side s.side) (same_bound s.bounded s') c'
    (s.table.advance w e) t'
  let len := (B.dates.rows f).length
  refine ⟨B',Y,N.2,93+9*len+(4+(j+l+1)+1)+1,?_,q,h ▸ v₁,by rwa [m],by rwa [m],?_⟩
  · have row := Hub.drain_spec (0,0,0) s.table.1 e
    simp only [prepass,World.data,Cost.bind,Cost.frame,row,buffer_eq,A,y,o]
    rfl
  have v : A.size = len := List.size_toArray
  have paid : bond p*Pouch.mass n (B.dates.reset f).rows + (Sweep.rate p*len + 9*len) =
      bond p*Pouch.mass n B.dates.rows := by
    have a := congrArg (bond p * ·) (Pouch.mass_erase B.dates.rows e)
    rw [Nat.mul_add] at a
    change _ + (bond p)*len = _ at a
    rw [← Nat.add_mul]
    exact a
  rw [v] at k'
  rw [balance_eq p K n B]
  omega

end GMP.Search.Harbor

/-!
# Processing the active rows of a high or low key
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

attribute [local irreducible] buffer sendOut Sweep.both Chime.rise Chime.lower

abbrev Rise (X : Type) := (Array Pair × Head) × Board X
abbrev Grow (X : Type) := (Array Pair × Bool) × Board X × IDs

def high (p : Library X) (z : Rise X) :=
  Cost.bind (Cost.frame buffer ((z.1,z.2.2),z.2.1)) fun y =>
  Cost.bind (Cost.frame (Chime.rise p) (y.1.2,y.1.1.1,y.1.1.2,y.2)) fun a =>
  sendOut (a.2.2.2,a.1)

def low (p : Library X) (z : Grow X) :=
  Cost.bind (Cost.frame buffer ((z.1,z.2.1.2,z.2.2),z.2.1.1)) fun y =>
  Cost.bind (Cost.frame (Chime.lower p) (y.1.2.1,y.1.1.1,y.1.1.2,y.2,y.1.2.2)) fun a =>
  Cost.bind (Cost.frame sendOut (a.2.2.2.2,a.2.2.2.1,a.1)) fun b =>
  ret (b.2.1,b.1)

theorem high_checked (p : Library X) : Checked Bit (high p) := by
  unfold high; certify_cost [buffer_checked (X:=X),Chime.rise_checked p,sendOut_checked (X:=X)]

theorem low_checked (p : Library X) : Checked Bit (low p) := by
  unfold low; certify_cost [buffer_checked (X:=X),Chime.lower_checked p,sendOut_checked (X:=X)]

theorem high_spec (s : Ready p k K n v d x J B) (c : Chime.Simple A.toList)
    (h : Chime.Request K d x y B.rows A.toList) (m : x ≤ y) :
    ∃ B' Y P a, high p ((A,v,d),B.data) = ((B'.data,P),a) ∧
      Ready p k K n v d y (combine J Y) B' ∧ B'.file.1 = B.file.1 ∧
      Chime.Raise B.rows B'.rows A.toList ∧ Chime.Fixed B.rows B'.rows A.toList ∧
      Replies K d B'.rows Y P ∧ (∀ i j, Y i j → y = i) ∧
      a + balance p K n B' + 500*P.size ≤
        15 + (Folio.charge p + 575)*A.size + balance p K n B := by
  obtain ⟨w',R,Y,N,b,y₀,v₀,g,z,u,f,e,t,k,l⟩ :=
    Chime.rise_spec s.file s.side c s.calm h m (rate p) NoMail
  obtain ⟨B',j,o,q,w,h₁,r,fee⟩ := close g z (rise_bound s.bounded u f) e s.table t
  refine ⟨B',Y,N.2,4+(b+j+1)+1,?_,q,h₁ ▸ v₀,by rwa [w],by rwa [w],by rwa [w],k,?_⟩
  · simp only [high,World.data,Cost.bind,Cost.frame,buffer_eq,y₀,o]
  rw [balance_eq p K n B]
  omega

theorem low_spec (s : Ready p k K n v d x J B) (c : Chime.Simple A.toList)
    (h : Chime.Start K d B.rows A.toList) (U : IDs) :
    ∃ B' V a, low p ((A,v),B.data,U) = ((B'.data,V),a) ∧
      Ready p k K n v d x J B' ∧ B'.file.1 = B.file.1 ∧
      Chime.Lower B.rows B'.rows A.toList ∧ Chime.Fixed B.rows B'.rows A.toList ∧
      Chime.Reports B.rows A.toList U V ∧
      a + balance p K n B' + rate p * V.size ≤
        16 + (Folio.charge p + 404)*A.size + balance p K n B + rate p * U.size := by
  obtain ⟨w',R,N,V,b,y₀,v₀,g,z,u,f,e,t,k,l⟩ :=
    Chime.lower_spec s.file s.side c s.calm h (rate p) NoMail U
  obtain ⟨B',j,o,q,w,h₁,_,fee⟩ := close g z (lower_bound s.bounded u f) e s.table t
  refine ⟨B',V,4+(b+(j+0+1)+1)+1,?_,q,h₁ ▸ v₀,by rwa [w],by rwa [w],k,?_⟩
  · simp only [low,World.data,Cost.bind,Cost.frame,buffer_eq,y₀,o,ret]
  rw [balance_eq p K n B]
  omega

end GMP.Search.Harbor

/-!
# Issuing all notices created by one registration
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

attribute [local irreducible] buffer sendOut Sweep.both Chime.rise Chime.lower

def enroll (p : Library X) (z : Board X × ℕ × Docket.Label) :=
  Cost.bind (Cost.frame buffer ((z.1.2,z.2),z.1.1)) fun y =>
  Cost.bind (Cost.frame (Hall.register p) (y.1.1,y.2,y.1.2)) fun a =>
  Cost.bind (Cost.frame sendOut (a.2.2,a.2.1,a.1)) fun b =>
  ret (b.2.1,b.1)

theorem enroll_checked (p : Library X) : Checked Bit (enroll p) := by
  unfold enroll; certify_cost [buffer_checked (X:=X),Hall.register_checked p,sendOut_checked (X:=X)]

variable {m : Sample} {mode : Mode}

theorem Bounded.enter (b : Bounded n K Q) (g : ℕ) (a : ℕ) (t : Phase)
    (mode : Mode) (s : 2*level m < n) :
    Bounded n K (Function.update Q g (((Q g).file a m mode).record t)) := by
  intro i p
  by_cases y : i = g
  · subst i
    rw [Function.update_self]
    have h : ∀ j < ((Q g).more a m).b.n, 2*((Q g).more a m).b.height j < n := by
      intro j w
      change j < (Q g).b.n + 1 at w
      simp only [System.height,Card.more,entered]
      by_cases p₁ : j = (Q g).b.n
      · rw [ite_eq_left p₁]; exact s
      rw [ite_eq_right p₁]
      exact b _ p j (by omega)
    cases mode with
    | lamp u => cases u <;> exact h
    | _ => exact h
  rw [Function.update_of_ne y]
  exact b _ p

structure Entry (q : Card) (n d h a : ℕ) (m : Sample) (mode : Mode) : Prop where
  depth : q.b.k ≤ 2^h
  space : q.b.n + 1 < q.b.k
  allowed : Allowed q.b.k m
  low : 2*level m < n
  valid : mode.ok (q.more a m) d q.b.n

attribute [local irreducible] Hall.register

theorem enroll_spec (s : Ready p k K n v d x J B) (u : g < K)
    (e : Entry (B.rows g) n d h a m mode) :
    ∃ B' t j, enroll p (B.data,g,Docket.label v h a m mode) =
        ((B'.data,(B.rows g).b.n),j) ∧ Ready p k K n v d x J B' ∧
      B'.file.1 = B.file.1 ∧
      B'.rows = Function.update B.rows g (((B.rows g).file a m mode).record t) ∧
      j + balance p K n B' ≤ 12 + Hall.entryPrice p (B.rows g).b.k h (rate p) +
        balance p K n B := by
  obtain ⟨w',N,q,b,z,f,g₀,⟨t,rfl⟩,s',r,l⟩ :=
    Hall.register_spec s.file u (s.calm _ u) a m (rate p) e.depth e.space e.allowed e.valid NoMail
  rw [s.side _ u] at z
  have side : (((B.rows g).file a m mode).record t).b.up = (B.rows g).b.up := by
    cases mode with
    | lamp u => cases u <;> rfl
    | _ => rfl
  obtain ⟨B',j,o,q',w,h₁,_,fee⟩ :=
    close g₀ (Chime.side_update s.side side) (s.bounded.enter _ a t mode e.low)
      (Chime.calm_update s.calm s' (.refl _)) s.table r
  refine ⟨B',t,4+(b+(j+0+1)+1)+1,?_,q',h₁ ▸ f,w,?_⟩
  · simp only [enroll,World.data,Cost.bind,Cost.frame,buffer_eq,z,o,ret]
  rw [balance_eq p K n B]
  omega

end GMP.Search.Harbor

/-!
# The initial lower and upper stores
-/

namespace GMP.Search.Harbor

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini Mini.Local Desk Docket Press Hall Sweep
open Street (Pair)

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X} {w w' : Folio.File X}
  {k i j n r K h f g a d x y t : ℕ} {v : Bool} {b c : System}
  {M M' N : Mail} {J I Y T : Mini.Rel} {U V : IDs} {Q R S : ℕ → Card}
  {l L : List Pair} {A : Array Pair}

  {B B' : World X} {H : Hub.Sheet Token} {P : Array Post.Ticket}

attribute [local irreducible] buffer sendOut Sweep.both Chime.rise Chime.lower

def initial (k K n : ℕ) (v : Bool) (t : Kit) : World X :=
  ⟨fun _ => Docket.blank k v,Folio.unused t K,Hub.initial (0,0,0) n⟩

def fresh (z : Kit × ℕ × ℕ) : Run (Board X) :=
  Cost.bind (Cost.frame Folio.empty (z.2.2,z.1,z.2.1)) fun a =>
  Cost.frame (Pouch.empty (0,0,0)) (a.2,a.1)

theorem fresh_checked (p : Library X) : Checked Bit (fresh (X:=X)) := by
  unfold fresh; certify_cost [Folio.empty_checked p,Pouch.empty_checked (0,0,0) Sweep.scalar]

theorem fresh_eq (k K n : ℕ) (v : Bool) (t : Kit) :
    fresh (X:=X) (t,K,n) = ((initial k K n v t).data,27) := by
  simp only [fresh,Cost.bind,Cost.frame,Folio.empty_eq,(Pouch.empty_spec (0,0,0) n).2]
  rfl

theorem initial_good (p : Library X) (K n : ℕ) (v : Bool) {t : Kit}
    (w : Kit.Valid k t) (e : 0 < k) : Ready p k K n v 0 0 Hall.none (initial k K n v t) := by
  refine ⟨Folio.unused_good _ _ _ w e,fun _ _ => rfl,?_,fun _ _ => blank_stable ..,
    Hub.ready_initial ..,?_⟩
  · intro g u i h
    exact (Nat.not_lt_zero _ h).elim
  intro d _ g i j
  exact iff_of_false List.not_mem_nil (fun t => t.2.1.elim)

theorem initial_price (p : Library X) (k K n : ℕ) (v : Bool) (t : Kit) :
    balance p K n (initial k K n v t) = 0 := by
  simp [balance,initial,Folio.reserve_zero,Hub.initial,Pouch.mass]

end GMP.Search.Harbor

