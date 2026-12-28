import GMP.Time.Search.QuayGrow

/-!
# A raw-key turn queue for the miniature calendar
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

def waiting (b d x : ℕ) (J : Mini.Rel) (i j : ℕ) :=
  J i j ∧ day b i j = d ∧ x < i

def next (b d x y : ℕ) (J : Mini.Rel) :=
  ∀ ⦃i j⦄, waiting b d x J i j → y ≤ i
def idle (b d x : ℕ) (J : Mini.Rel) :=
  ∀ ⦃i j⦄, ¬waiting b d x J i j
def need (b d x : ℕ) (J : Mini.Rel) (i : ℕ) :=
  ∃ j, waiting b d x J i j

def pending (b m d x : ℕ) (J : Mini.Rel) (R : Sheet Pair) :=
  ∀ ⦃f i⦄, valid m f i → ∀ j k, (j,k) ∈ R.rows (addr m f i) ↔
    f = d ∧ i = j ∧ waiting b d x J i k

structure Queue (b m d x : ℕ) (J : Mini.Rel) (R : Sheet Pair) : Prop where
  ready : Hub.Ready R (m*m)
  valid : ∀ ⦃i j⦄, J i j → Line.Valid b m (day b i j) i
  past : ∀ ⦃i j⦄, J i j → day b i j ≤ d
  slots : pending b m d x J R

structure Mail (b m d : ℕ) (Y : Mini.Rel) (P : Harbor.Payload) : Prop where
  exact : ∀ e, e ∈ P ↔ ∃ i j, Y i j ∧ e = Press.sentNow d i j
  valid : ∀ ⦃i j⦄, Y i j → Line.Valid b m d i
  date : ∀ ⦃i j⦄, Y i j → day b i j = d

theorem letters (s : Quay.Replies b n d v L C Y P) (o : Order b m k n L) :
    Mail b m d Y P := by
  refine ⟨s.1,?_,fun _ _ h => (s.2 h).2⟩
  intro i j h
  obtain ⟨u,e⟩ := s.2 h
  obtain ⟨a,_,x,y,z⟩ := u.high o
  unfold day at e
  exact ⟨⟨by omega,y⟩,a,by omega⟩

theorem Mail.whereAt (s : Mail b m d Y P) :
    ((f,x),i,j) ∈ P ↔ f = d ∧ x = i ∧ Y i j := by
  rw [s.exact]
  constructor
  · rintro ⟨p,q,t,r⟩
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := by simpa [Press.sentNow] using r
    exact ⟨rfl,rfl,t⟩
  rintro ⟨rfl,rfl,t⟩
  exact ⟨_,_,t,rfl⟩

theorem Mail.fit (s : Mail b m d Y P) : ∀ t ∈ P, fits m t := by
  intro t e
  obtain ⟨_,_,h,rfl⟩ := (s.exact t).mp e
  exact (s.valid h).1

end GMP.Search.Tide

/-!
# The opening-day and single-turn transformations of a report queue
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

theorem Queue.empty (b m : ℕ) :
    Queue b m 0 0 Hall.none (initial (0,0) (m*m)) := by
  refine ⟨ready_initial ..,fun _ _ h => h.elim,fun _ _ h => h.elim,?_⟩
  intro u v _ i j
  simp [Hub.initial,waiting,Hall.none]

theorem Queue.dawn (w : Queue b m d x J R) (u : idle b d x J) (r : d < f) :
    Queue b m f 0 J R := by
  refine ⟨w.ready,w.valid,fun _ _ h => (w.past h).trans r.le,?_⟩
  intro t v e i j
  rw [w.slots e]
  exact iff_of_false (fun h => u h.2.2)
    (fun h => r.not_ge (h.2.2.2.1 ▸ w.past h.2.2.1))

theorem Queue.insert (w : Queue b m d x J R) (u : Mail b m d Y P)
    (r : ∀ ⦃i j⦄, Y i j → x < i) (e : Hub.Ready (deposit R m P) (m*m)) :
    Queue b m d x (Press.combine J Y) (deposit R m P) := by
  refine ⟨e,?_,?_,?_⟩
  · rintro i j (p|p)
    · exact w.valid p
    rw [u.date p]
    exact u.valid p
  · rintro i j (p|p)
    · exact w.past p
    exact (u.date p).le
  intro z i a j t
  rw [deposited a u.fit,w.slots a,u.whereAt]
  constructor
  · rintro (⟨rfl,rfl,h,z,k⟩|⟨rfl,rfl,h⟩)
    · exact ⟨rfl,rfl,.inl h,z,k⟩
    exact ⟨rfl,rfl,.inr h,u.date h,r h⟩
  rintro ⟨rfl,rfl,h|h,z,k⟩
  · exact .inl ⟨rfl,rfl,h,z,k⟩
  exact .inr ⟨rfl,rfl,h⟩

def bundle (b d x : ℕ) (J : Mini.Rel) : Mini.Rel :=
  fun i j => J i j ∧ i = x ∧ day b i j = d

theorem Queue.read (w : Queue b m d x J R) (a : Tray.valid m d y) (p : x < y) :
    Post.Letters (R.rows (addr m d y)).toArray (bundle b d y J) := by
  intro i j
  rw [List.mem_toArray,w.slots a]
  constructor
  · rintro ⟨_,rfl,r,s,_⟩
    exact ⟨r,rfl,s⟩
  rintro ⟨r,rfl,s⟩
  exact ⟨rfl,rfl,r,s,p⟩

theorem Queue.take (w : Queue b m d x J R) (a : Tray.valid m d y) (p : x < y)
    (h : next b d x y J) : Queue b m d y J (R.reset (addr m d y)) := by
  refine ⟨w.ready.reset (addr_lt a),w.valid,w.past,?_⟩
  intro f i r j k
  rw [erased,w.slots r,ne_eq,addr_eq a r]
  constructor
  · rintro ⟨l,rfl,rfl,z⟩
    exact ⟨rfl,rfl,z.1,z.2.1,lt_of_le_of_ne (h z) (fun t => l ⟨rfl,t⟩)⟩
  rintro ⟨rfl,rfl,z,t,e⟩
  exact ⟨fun l => e.ne l.2,rfl,rfl,z,t,p.trans e⟩

end GMP.Search.Tide

/-!
# Posting all current keys before opening the stable day queue
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

theorem Mail.add (u : Mail b m d Y P) (h : Line.Header b m H)
    (r : Hub.Ready (included H P) m) : Line.Header b m (included H P) := by
  refine ⟨r,?_⟩
  intro i j g
  rcases (contains ..).mp g with l|⟨x,y,k⟩
  · exact h.static l
  obtain ⟨rfl,rfl,t⟩ := u.whereAt.mp k
  exact u.valid t

theorem prior (H : Sheet ℕ) (P : Harbor.Payload) (s : Stamp)
    (p : Line.Recorded H s) : Line.Recorded (included H P) s :=
  (contains ..).mpr (.inl p)

theorem Queue.empty_day (u : Mail b m f Y P) (w : Queue b m d x J R) (l : d < f)
    (H : Sheet ℕ) (e : need b f 0 (Press.combine J Y) i) :
    Line.Recorded (included H P) (atTime f i) := by
  obtain ⟨j,a,r,_⟩ := e
  have k : Y i j := a.resolve_left (fun t => l.not_ge (r ▸ w.past t))
  exact (contains ..).mpr (.inr ⟨i,j,u.whereAt.mpr ⟨rfl,rfl,k⟩⟩)

theorem future (p : ∀ i j, Y i j → y = i)
    (z : need b d y (Press.combine J Y) i) (l : x < y) : need b d x J i := by
  obtain ⟨j,h,u,a⟩ := z
  exact ⟨j,h.resolve_right (fun v => a.ne (p _ _ v)),u,l.trans a⟩

theorem before (h : next b d x y J) (p : ∀ i j, Y i j → y = i) :
    next b d x y (Press.combine J Y) := by
  rintro i j ⟨u|u,t,e⟩
  · exact h ⟨u,t,e⟩
  exact (p _ _ u).le

def Sound (n : ℕ) (v : Bool) (L : List Ticket) (C : Marks) (J : Mini.Rel) :=
  ∀ ⦃i j⦄, J i j → Join n v C L i j

theorem Sound.set (h : Sound n v L C J) (p : y ≠ 0) (w : Bool) :
    Sound n v L (C.set w y) J := by
  intro i j m
  obtain ⟨s,t,a,c,d,g⟩ := h m
  exact ⟨s,t,a,(set_high p).mpr (.inl c),(set_low p).mpr (.inl d),g⟩

theorem Sound.append (h : Sound n v L C J) (R : List Ticket) :
    Sound n v (L++R) C J := by
  intro i j m
  obtain ⟨s,t,⟨u,r,g⟩,k⟩ := h m
  exact ⟨s,t,⟨List.mem_append_left _ u,List.mem_append_left _ r,g⟩,k⟩

theorem Sound.add (h : Sound n v L C J) (u : Quay.Replies b n d v L C Y P) :
    Sound n v L C (Press.combine J Y) :=
  fun _ _ e => e.elim (fun z => h z) (fun k => (u.2 k).1)

end GMP.Search.Tide

/-!
# Combining prepass reports with the immediate fresh rows of this turn
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

def drain (z : (Harbor.Payload × ℕ × ℕ × ℕ) × Bags Pair) :=
  let p := z.1
  Cost.bind (Cost.mul p.2.1 p.2.2.1) fun i =>
  Cost.bind (Cost.add i p.2.2.2) fun k =>
  Cost.bind (Cost.frame Tray.inscribe (k,p.1,p.2.1,z.2)) fun w =>
  Pouch.drain (0,0) (w.2.2.2,w.1)

theorem drain_checked : Checked Bit drain := by
  certify_cost [inscribe_checked,Pouch.drain_checked (0,0) (.pair .index .index)]

attribute [local irreducible] Tray.inscribe Pouch.drain

theorem drain_spec (s : Queue b m d x J R) (u : Mail b m d Y P)
    (w : ∀ i j, Y i j → y = i) (p : x < y) (a : Tray.valid m d y)
    (l : next b d x y J) :
    ∃ R' Q c, drain ((P,m,d,y),R.data) = ((R'.data,Q),c) ∧
      Queue b m d y (Press.combine J Y) R' ∧
      Post.Letters Q (bundle b d y (Press.combine J Y)) ∧
      mass (m*m) R'.rows + Q.size = mass (m*m) R.rows + P.size ∧
      c ≤ 104+141*P.size+9*Q.size := by
  obtain ⟨i,r,t,h,f⟩ := inscribe_spec s.ready u.fit
  let T := deposit R m P
  let z := addr m d y
  let L := T.rows z
  have g : Queue b m d x (Press.combine J Y) T := s.insert u
    (fun i j t => (w i j t) ▸ p) t
  refine ⟨T.reset z,L.toArray,1+(1+(i+(93+9*L.length)+1)+1)+1,?_,
    g.take a p (before l w),g.read a p,?_,?_⟩
  · simp only [drain,Cost.bind,Cost.mul,Cost.add,Cost.frame,r]
    exact congrArg (fun w : Run (Bags Pair × Array Pair) =>
      (w.1,1+(1+(i+w.2+1)+1)+1)) (Hub.drain_spec (0,0) t (addr_lt a))
  · rw [List.size_toArray,← h]
    exact mass_erase _ (addr_lt a)
  simp only [List.size_toArray]
  omega

end GMP.Search.Tide

/-!
# Unifying mailbox and row invariants for one orientation
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

structure Device (X : Type) where
  store : Quay.Store X
  queue : Sheet Pair
  log : Mini.Rel

abbrev UnitData (X : Type) := Quay.Data X × Bags Pair
abbrev Joint (X : Type) := UnitData X × Bags ℕ

def Device.data (B : Device X) : UnitData X := (B.store.data,B.queue.data)
def together (B : Device X) (H : Sheet ℕ) : Joint X := (B.data,H.data)

structure OK (p : Library X) (b m n k : ℕ) (v : Bool) (d x : ℕ)
    (L : List Ticket) (C : Marks) (B : Device X) : Prop where
  good : Quay.Good p m n k v d x L C B.log B.store
  index : Queue b m d x B.log B.queue
  sound : Sound n v L C B.log

noncomputable def funds (p : Library X) (m n : ℕ) (B : Device X) :=
  1000*reserve p m n B.store + 2000*mass (m*m) B.queue.rows
def onHold (m : ℕ) (H : Sheet ℕ) := 400000*Line.count m H

def start (X : Type) (k m n : ℕ) (v : Bool) (t : Mini.Kit) : Device X :=
  ⟨Quay.initial X k m n v t,Hub.initial (0,0) (m*m),Hall.none⟩

def boot (z : Mini.Kit × ℕ × ℕ) : Run (UnitData X) :=
  Cost.bind (Cost.mul z.2.1 z.2.1) fun u =>
  Cost.bind (Cost.frame Quay.begin (u,z)) fun g =>
  Cost.frame (Pouch.empty (0,0)) (g.2,g.1)

theorem boot_checked (p : Library X) : Checked Bit (boot (X:=X)) := by
  certify_cost [Quay.begin_checked p,Pouch.empty_checked (0,0) (.pair .index .index)]

theorem boot_spec (p : Library X) (b m n : ℕ) (v : Bool) {t : Mini.Kit}
    (w : Mini.Kit.Valid k t) (e : 0 < k) :
    let B := start X k m n v t
    boot (t,m,n) = (B.data,94) ∧ OK p b m n k v 0 0 [] Muster.empty B ∧ funds p m n B = 0 := by
  obtain ⟨a,h,z⟩ := Quay.begin_spec p m n v w e
  refine ⟨?_,⟨h,Queue.empty ..,fun _ _ h => h.elim⟩,?_⟩
  · simp only [boot,Cost.bind,Cost.frame,Cost.mul,a,(Pouch.empty_spec (0,0) (m*m)).2]
    rfl
  simp [funds,start,z,mass,Hub.initial]

end GMP.Search.Tide

/-!
# Posting all local turn candidates at the start of Join
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

variable {B B' : Device X} {U V : Press.IDs} {A : Tickets}

def openDay (p : Library X) (z : (Bool × ℕ × ℕ) × Joint X) :=
  let a := z.2
  Cost.bind (Cost.frame (Quay.morning p)
    ((z.1.2.2,a.1.2,a.2),(z.1.1,z.1.2.1),a.1.1)) fun t =>
  Cost.bind (Cost.frame Tray.file (t.2.1,(t.2.2,t.1.1),t.1.2)) fun r =>
  ret ((r.1,r.2.1),r.2.2)

theorem openDay_checked (p : Library X) : Checked Bit (openDay p) := by
  unfold openDay
  certify_cost [Quay.morning_checked p,Tray.file_checked]

attribute [local irreducible] Quay.morning Tray.file

theorem openDay_spec (w : OK p b m n k v d x L C B) (o : Order b m k n L)
    (h : Line.Header b m H) (l : d < f) (a : f < m)
    (u : idle b d x B.log) (t : Stall.Gap b n v C L d f) :
    ∃ B' H' c, openDay p ((v,f,m),together B H) = (together B' H',c) ∧
      OK p b m n k v f 0 L C B' ∧ Line.Header b m H' ∧
      (∀ i, need b f 0 B'.log i → Line.Recorded H' (atTime f i)) ∧
      (∀ s, Line.Recorded H s → Line.Recorded H' s) ∧
      Mini.Local.Included B.log B'.log ∧
      c+funds p m n B'+onHold m H' ≤ 116012+funds p m n B+onHold m H := by
  obtain ⟨W',Y,P,i,r,g,s,z⟩ := Quay.morning_spec w.good o l a t
  have p₀ := letters s o
  obtain ⟨j,q,r',h',t',w',y⟩ := Tray.file_spec w.index.ready h.ready p₀.fit
  have u' := (w.index.dawn u l).insert p₀
    (fun _ _ c => Nat.pos_of_ne_zero (p₀.valid c).2.1) r'
  refine ⟨⟨W',deposit B.queue m P,Press.combine B.log Y⟩,included H P,i+(j+0+1)+1,?_,
    ⟨g,u',w.sound.add s⟩,p₀.add h h',fun _ => Queue.empty_day p₀ w.index l H,
    prior H P,fun _ _ => Or.inl,?_⟩
  · simp only [openDay,together,Device.data,Cost.bind,Cost.frame,r,q,ret]
  simp only [funds,onHold,Line.count,t',w']
  omega

end GMP.Search.Tide

/-!
# Processing a complete local turn at a prescribed high key
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

variable {B B' : Device X} {U V : Press.IDs} {A : Tickets}

def pulse (p : Library X) (z : (Bool × ℕ × ℕ × ℕ) × UnitData X) :=
  let a := z.1.2
  Cost.bind (Cost.frame (Quay.turn p)
    ((a,z.2.2),(z.1.1,a.1,a.2.1),z.2.1)) fun w =>
  Cost.bind (Cost.frame Tide.drain
    (w.2.1,(w.2.2,w.1.1.2.2,w.1.1.1,w.1.1.2.1),w.1.2)) fun g =>
  ret ((g.1,g.2.1),g.2.2)

theorem pulse_checked (p : Library X) : Checked Bit (pulse p) := by
  unfold pulse
  certify_cost [Quay.turn_checked p,Tide.drain_checked]

structure Change (b d x y : ℕ) (J J' : Mini.Rel) (Q : Edges) : Prop where
  prior : Mini.Local.Included J J'
  made : ∀ ⦃i j⦄, J' i j → J i j ∨ i = y ∧ day b i j = d
  future : ∀ ⦃i⦄, need b d y J' i → need b d x J i
  entries : Post.Letters Q (bundle b d y J')

attribute [local irreducible] Quay.turn Tide.drain

theorem pulse_spec (w : OK p b m n k v d x L C B) (o : Order b m k n L)
    (l : x < y) (a : Tray.valid m d y) (u : next b d x y B.log) (t : ¬C.H y → OnTime n v C d y L) :
    ∃ B' Q c, pulse p ((v,d,y,m),B.data) = ((B'.data,Q),c) ∧
      OK p b m n k v d y L (C.set true y) B' ∧ Change b d x y B.log B'.log Q ∧
      c+funds p m n B'+1000*Q.size ≤ 137106+funds p m n B := by
  obtain ⟨W',Y,P,i,r,g,s,h,z⟩ := Quay.turn_spec w.good o l a.2 t
  have p₀ := letters s o
  obtain ⟨R',Q,j,q,e,b',f,c⟩ := Tide.drain_spec w.index p₀ h l a u
  refine ⟨⟨W',R',Press.combine B.log Y⟩,Q,i+(j+0+1)+1,?_,
    ⟨g,e,(w.sound.set (show y ≠ 0 by omega) true).add s⟩,
    ⟨fun _ _ => Or.inl,?_,fun _ u => future h u l,b'⟩,?_⟩
  · simp only [pulse,Device.data,Cost.bind,Cost.frame,r,q,ret]
  · exact fun _ _ p => p.imp_right fun a => ⟨(h _ _ a).symm,p₀.date a⟩
  simp only [funds]
  omega

end GMP.Search.Tide

/-!
# Changes between turns leave the pending arrays intact
-/

namespace GMP.Search.Tide

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Stall Quay Relay Pouch Hub Tray
open Desk (Library)
open Street (Edges)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {i j k r d x y f b m n c e z : ℕ} {v : Bool} {X : Type} {p : Library X}
  {L : List Ticket} {C : Marks} {M : Quay.Store X} {J J' Y : Mini.Rel}
  {P : Harbor.Payload} {Q : Edges} {H H' : Sheet ℕ} {R R' : Sheet Pair}

variable {B B' : Device X} {U V : Press.IDs} {A : Tickets}

def enter (p : Library X) (z : Tickets × Info × UnitData X) :=
  Cost.bind (Cost.frame (Quay.enter p) (z.2.2.2,z.1,z.2.1,z.2.2.1)) fun v =>
  ret (v.2.1,v.2.2.2,v.1)
def prime (z : ℕ × UnitData X) :=
  Cost.bind (Cost.frame Quay.prime (z.2.2,z.1,z.2.1)) fun v => ret (v.2,v.1)
def grow (p : Library X) (z : (Bool × ℕ) × UnitData X × Press.IDs) :=
  Cost.bind (Cost.frame (Quay.grow p) (z.2.1.2,z.1,z.2.1.1,z.2.2)) fun v =>
  ret ((v.2.1,v.1),v.2.2)

theorem enter_checked (p : Library X) : Checked Bit (enter p) := by
  unfold enter; certify_cost [Quay.enter_checked p]
theorem prime_checked : Checked Bit (prime (X:=X)) := by
  certify_cost [Quay.prime_checked (X:=X)]
theorem grow_checked (p : Library X) : Checked Bit (grow p) := by
  unfold grow; certify_cost [Quay.grow_checked p]

def rate (p : Library X) (k h : ℕ) := 1000*(Quay.tariff p k h+4)
def note (p : Library X) := 1000*Harbor.rate p

attribute [local irreducible] Quay.enter Quay.prime Quay.grow

theorem enter_spec (w : OK p b m n k v d x L C B) (o : Order b m k n (L++A.toList))
    (a : k ≤ 2^r) (t : All n v C d L A.toList) :
    ∃ B' c, enter p (A,(n,r,v),B.data) = ((A,B'.data),c) ∧
      OK p b m n k v d x (L++A.toList) C B' ∧ B'.log = B.log ∧
      c+funds p m n B' ≤ 4001+rate p k r*A.size+funds p m n B := by
  obtain ⟨W',i,e,h,c⟩ := Quay.enter_spec w.good o a t
  refine ⟨⟨W',B.queue,B.log⟩,i+1,?_,⟨h,w.index,w.sound.append _⟩,rfl,?_⟩
  · simp only [enter,Device.data,Cost.bind,Cost.frame,e,ret,Nat.add_zero]
  simp only [funds,rate,Nat.mul_assoc]
  omega

theorem prime_spec (w : OK p b m n k v d x L C B) (o : Order b m k n L)
    (a : y ≠ 0) (u : y < m) (h : ∀ t ∈ L, Guild.key t ≠ y) :
    ∃ B' c, prime (y,B.data) = (B'.data,c) ∧
      OK p b m n k v d x L (C.set true y) B' ∧ B'.log = B.log ∧
      c+funds p m n B' ≤ 121001+funds p m n B := by
  obtain ⟨W',i,e,g,c⟩ := Quay.prime_spec w.good o a u h
  refine ⟨⟨W',B.queue,B.log⟩,i+1,?_,⟨g,w.index,w.sound.set a _⟩,rfl,?_⟩
  · simp only [prime,Device.data,Cost.bind,Cost.frame,e,ret,Nat.add_zero]
  simp only [funds]
  omega

theorem grow_spec (w : OK p b m n k v d x L C B) (o : Order b m k n L)
    (a : y ≠ 0) (u : y < m) (h : Last C y) (z : Future n v C d y L) (U : Press.IDs) :
    ∃ B' V c, grow p ((v,y),B.data,U) = ((B'.data,V),c) ∧
      OK p b m n k v d x L (C.set false y) B' ∧ B'.log = B.log ∧ Found n v C L y U V ∧
      c+funds p m n B'+note p*V.size ≤ 138001+funds p m n B+note p*U.size := by
  obtain ⟨W',V,i,e,g,f,c⟩ := Quay.grow_spec w.good o a u h z U
  refine ⟨⟨W',B.queue,B.log⟩,V,i+1,?_,⟨g,w.index,w.sound.set a _⟩,rfl,f,?_⟩
  · simp only [grow,Device.data,Cost.bind,Cost.frame,e,ret,Nat.add_zero]
  simp only [funds,note,Nat.mul_assoc]
  omega

end GMP.Search.Tide

