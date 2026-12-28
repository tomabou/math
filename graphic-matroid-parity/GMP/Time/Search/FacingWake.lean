import GMP.Time.Search.FrostVisit

/-!
# A shared clock for the relay network and the local graphs
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

structure Bank (X : Type) where
  outer : Log
  inner : Tide.Device X

abbrev Data (X : Type) := Line.Data × Tide.UnitData X
abbrev Pane (X : Type) := Data X × Pouch.Bags ℕ

variable {V V' : Bank X}

def Bank.data (V : Bank X) : Data X := (V.outer.port.data,V.inner.data)
def pane (V : Bank X) (H : Hub.Sheet ℕ) : Pane X := (V.data,H.data)
def Bank.sent (V : Bank X) : Links :=
  fun i j => V.outer.sent i j ∨ V.inner.log i j

structure OK (lib : Library X) (E : Config) (B : Book) (p : Bool)
    (C : Marks) (d x : ℕ) (V : Bank X) : Prop where
  gate : Legal E B p C d x V.outer
  core : Tide.OK lib E.pitch E.limit E.width E.slots p d x B.L C V.inner

noncomputable def funds (lib : Library X) (E : Config) (B : Book)
    (p : Bool) (V : Bank X) :=
  Transit.funds E B p V.outer + Tide.funds lib E.limit E.width V.inner

noncomputable def credit (lib : Library X) (E : Config) (B : Book)
    (p : Bool) (V : Bank X) (H : Hub.Sheet ℕ) :=
  funds lib E B p V + Tide.onHold E.limit H

def need (E : Config) (B : Book) (p : Bool) (d x : ℕ) (V : Bank X)
    (τ : Relay.Stamp) :=
  Transit.due E B p d x V.outer τ ∨
    (ofLex τ).1 = d ∧ Tide.need E.pitch d x V.inner.log (ofLex τ).2

structure Entries (E : Config) (B B' : Book) (p : Bool) (d x f y : ℕ)
    (V V' : Bank X) (H H' : Hub.Sheet ℕ) (K : Relay.Stamp → Prop) : Prop where
  prior : ∀ τ, Line.Recorded H τ → Line.Recorded H' τ
  more : ∀ τ, need E B' p f y V' τ →
    need E B p d x V τ ∨ Line.Recorded H' τ ∧ K τ

def Tags (V V' : Bank X) :=
  V'.outer.sent = V.outer.sent ∧ V'.inner.log = V.inner.log

theorem Tags.eq (e : Tags V V') : V'.sent = V.sent := by
  unfold Bank.sent
  rw [e.1,e.2]

end GMP.Search.Facing

/-!
# Logical consequences of the shared clock
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {V V' : Bank X}

def first (E : Config) (B : Book) (p : Bool) (d x : ℕ) (V : Bank X)
    (y : ℕ) :=
  ∀ z, need E B p d x V (Relay.atTime d z) → y ≤ z

def idle (E : Config) (B : Book) (p : Bool) (d x : ℕ) (V : Bank X) :=
  ∀ z, ¬need E B p d x V (Relay.atTime d z)

theorem OK.clock (w : OK lib E B p C d x V) (s : need E B p d x V τ) :
    Relay.atTime d x < τ := by
  rcases s with s|⟨a,j,h⟩
  · exact w.gate.system.clock s
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨a.symm,h.2.2⟩)

theorem OK.valid (w : OK lib E B p C d x V)
    (s : need E B p d x V (Relay.atTime f y)) :
    Line.Valid E.pitch E.limit f y := by
  rcases s with s|⟨a,j,h⟩
  · exact w.gate.system.valid s
  change f = d at a
  exact (h.2.1.trans a.symm) ▸ w.core.index.valid h.1

theorem OK.first (w : OK lib E B p C d x V) (s : first E B p d x V y) :
    (∀ τ, Transit.due E B p d x V.outer τ → Relay.atTime d y ≤ τ) ∧
    Tide.next E.pitch d x y V.inner.log := by
  refine ⟨?_,fun i j h => s i (.inr ⟨rfl,_,h⟩)⟩
  intro τ h
  change Relay.atTime d y ≤ Relay.atTime (ofLex τ).1 (ofLex τ).2
  have k := Relay.atTime_lt.mp (w.gate.system.clock h)
  rcases k with k|⟨a,_⟩
  · exact Relay.atTime_le.mpr (.inl k)
  apply Relay.atTime_le.mpr
  refine .inr ⟨a,s _ (.inl ?_)⟩
  rw [a] at h ⊢
  exact h

theorem OK.proves (w : OK lib E B p C d x V) (g : Good E B) (s : V.sent i j) :
    Edge E B p C i j ∧ Relay.HighSide E.pitch i j ∧ Relay.day E.pitch i j ≤ d := by
  rcases s with e|e
  · obtain ⟨a,h,r⟩ := w.gate.proves g e
    exact ⟨a,h,(Relay.atTime_le.mp r).elim Nat.le_of_lt (fun p => p.1.le)⟩
  exact ⟨(g.join (w.core.sound e)).1,(g.join (w.core.sound e)).2,w.core.index.past e⟩

theorem Entries.same {K : Relay.Stamp → Prop}
    (h : Transit.Arrivals E B B' p V.outer V'.outer d x d x K H H')
    (e : V'.inner.log = V.inner.log) : Entries E B B' p d x d x V V' H H' K := by
  refine ⟨h.1,?_⟩
  rintro τ (l|⟨f,l⟩)
  · exact (h.2 τ l).imp Or.inl id
  rw [e] at l
  exact .inl (.inr ⟨f,l⟩)

theorem OK.change (h : OK lib E B p C d x V) {Q : Marks} (e : Q.L = C.L) :
    Legal E B p Q d x V.outer := by
  have s : sinks E B p Q = sinks E B p C := by unfold sinks; rw [e]
  exact ⟨s.symm ▸ h.gate.system,h.gate.sent⟩

end GMP.Search.Facing

/-!
# Starting the paired network and local calendar
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {V V' : Bank X}

abbrev Setup := (Mini.Kit × Pair) × Transit.Start

def start (z : Setup) : Run (Batch × Pane X) :=
  Cost.bind (Cost.frame Tide.boot (z.2,z.1)) fun r =>
  Cost.bind (Cost.frame Transit.launch (r.2,r.1)) fun t =>
  ret (t.2.1,(t.2.2.1,t.1),t.2.2.2)

def setup (E : Config) (p : Bool) (H : Hub.Sheet ℕ)
    (kit : Mini.Kit) (P : Batch) : Setup :=
  ((kit,E.limit,E.width),Transit.start E p H P)

theorem start_checked (lib : Library X) : Checked Bit (start (X:=X)) := by
  certify_cost [Tide.boot_checked lib,Transit.launch_checked]

structure Boot (lib : Library X) (E : Config) (B : Book) (p : Bool)
    (H H' : Hub.Sheet ℕ) (V : Bank X) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B p Muster.empty 0 0 V
  head : Line.Header E.pitch E.limit H'
  prior : ∀ τ, Line.Recorded H τ → Line.Recorded H' τ
  quiet : ∀ τ, ¬need E B p 0 0 V τ
  empty : ∀ i j, ¬V.sent i j
  paid : c+credit lib E B p V H' ≤ 96+Transit.levy E P+Tide.onHold E.limit H

attribute [local irreducible] Transit.launch Tide.boot

theorem start_spec (lib : Library X) (z : Good E B) (h : Line.Header E.pitch E.limit H)
    (m : B.U = fun _ => False) (a : B.clock = 1) (l : B.L = [])
    (w : Bundle P.toList (City.Arcs E.a B.Z)) (p : Bool)
    (k : Mini.Kit.Valid E.slots kit) (t : 0 < E.slots) :
    ∃ V H' c, start (setup E p H kit P) = ((P,pane V H'),c) ∧
      Boot lib E B p H H' V P c := by
  obtain ⟨Y,H',i,s,u,b,n,o,r,g⟩ := Transit.launch_spec z h m a w p Muster.empty
  obtain ⟨f,x,y⟩ := Tide.boot_spec lib E.pitch E.limit E.width p k t
  let R := Tide.start X E.slots E.limit E.width p kit
  refine ⟨⟨Y,R⟩,H',94+(i+0+1)+1,?_,⟨u,l.symm ▸ x⟩,b,o,?_,?_,?_⟩
  · simp only [start,setup,pane,Bank.data,Cost.bind,Cost.frame,ret,f,s,R,Transit.book,Line.scene]
  · rintro τ (e|⟨_,j,t⟩)
    · exact r _ e
    exact t.1
  · rintro i j (e|e)
    · rw [show (Bank.mk Y R).outer.sent = Hub.none from n] at e
      exact e
    exact e
  simp only [credit,funds,R,y]
  omega

end GMP.Search.Facing

/-!
# Uploading both local memberships and relay arcs
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {V V' : Bank X}

abbrev ListInput (X : Type) := (Bool × ℕ) × Tickets × (ℕ × ℕ × Bool) × Tide.UnitData X

def add (lib : Library X) (z : ListInput X) :=
  Cost.bind (Cost.frame Chill.configure
    ((z.2.1,z.2.2.1),z.1,z.2.2.2)) fun a =>
  Tide.enter lib (a.1.1,a.1.2,a.2)

theorem add_checked (lib : Library X) : Checked Bit (add lib) := by
  certify_cost [Chill.configure_checked (X:=X),Tide.enter_checked lib]

def tax (lib : Library X) (E : Config) (A : Tickets) :=
  125006+Tide.rate lib E.slots E.depth*A.size

attribute [local irreducible] Chill.configure Tide.enter

theorem add_spec (g : Good E B) (l : OK lib E B p C d x V)
    (m : Fresh E B u) (e : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B (Chill.set C hot (raw u)) d x u) :
    ∃ R i, add lib ((hot,raw u),A,(E.width,E.depth,p),V.inner.data) = ((A,R.data),i) ∧
      Tide.OK lib E.pitch E.limit E.width E.slots p d x (B.push Z u A).L
        (Chill.set C hot (raw u)) R ∧
      R.log = V.inner.log ∧
      i+Tide.funds lib E.limit E.width R ≤ tax lib E A + Tide.funds lib E.limit E.width V.inner := by
  obtain ⟨Y,c,v,o,r,t⟩ :=
    Chill.configure_spec l.core g.rank (m.no_copy g) m.typed.key hot
  obtain ⟨R,i,s,z,a,b⟩ :=
    Tide.enter_spec o (g.push m e).rank g.depth (g.admit m e w p)
  refine ⟨R,c+i+1,?_,z,a.trans r,?_⟩
  · simp only [add,Cost.bind,Cost.frame,v,s]
  unfold tax
  omega

abbrev Letter := (Dimensions × Pair) × Frost.Name × Batch
abbrev Load (X : Type) := ((Bool × ℕ) × Tickets × (ℕ × ℕ × Bool)) × Letter × Pane X

def upload (lib : Library X) (z : Load X) :=
  let p := z.2.2
  Cost.bind (Cost.frame (add lib)
    ((z.2.1,p.1.1,p.2),z.1.1,z.1.2.1,z.1.2.2,p.1.2)) fun k =>
  Cost.bind (Cost.frame Transit.enroll (k.2,k.1)) fun q =>
  ret ((q.1.1,q.2.1),(q.2.2.1,q.1.2),q.2.2.2)

theorem upload_checked (lib : Library X) : Checked Bit (upload lib) := by
  certify_cost [add_checked lib,Transit.enroll_checked]

def fill (E : Config) (p hot : Bool) (V : Bank X) (H : Hub.Sheet ℕ)
    (u : Signal) (A : Tickets) (P : Batch) : Load X :=
  (((hot,raw u),A,E.width,E.depth,p),
    ((E.dim p,E.pitch,E.limit),(point u,u.id,raw u),P),pane V H)

def rate (lib : Library X) (E : Config) (A : Tickets) (P : Batch) :=
  2+tax lib E A+Transit.levy E P

end GMP.Search.Facing

/-!
# Maintaining exact logs across a new physical arrival
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {V V' : Bank X}

structure Insertion (lib : Library X) (E : Config) (B B' : Book) (p : Bool)
    (C : Marks) (d x : ℕ) (V V' : Bank X) (H H' : Hub.Sheet ℕ)
    (u : Signal) (A : Tickets) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B' p C d x V'
  head : Line.Header E.pitch E.limit H'
  log : Tags V V'
  more : Entries E B B' p d x d x V V' H H' (Line.At (stamp p u))
  paid : c+credit lib E B' p V' H' ≤ rate lib E A P + credit lib E B p V H

attribute [local irreducible] add Transit.enroll

theorem upload_spec (g : Good E B) (l : OK lib E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (m : Fresh E B u)
    (e : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B (Chill.set C hot (raw u)) d x u) :
    ∃ V' H' fee, upload lib (fill E p hot V H u A P) = (((A,P),pane V' H'),fee) ∧
      Insertion lib E B (B.push Z u A) p (Chill.set C hot (raw u)) d x V V' H H' u A P fee := by
  obtain ⟨R,i,k,z,d₁,f₁⟩ := add_spec g l m e w
  obtain ⟨Y,H',j,s,b,h',t,d₂,f₂⟩ :=
    Transit.enroll_spec g (l.change (Chill.low _ _ _)) h m e w
  refine ⟨⟨Y,R⟩,H',i+(j+0+1)+1,?_,⟨b,z⟩,h',⟨d₂,d₁⟩,Entries.same t d₁,?_⟩
  · simp only [Transit.form,Transit.book,Line.scene] at s
    simp only [upload,fill,pane,Bank.data,Cost.bind,Cost.frame,ret,k,s]
  simp only [credit,funds,rate]
  omega

end GMP.Search.Facing

/-!
# Delivering the two low discovery streams
-/

namespace GMP.Search.Facing

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {V V' : Bank X}

structure Finds (E : Config) (B : Book) (p : Bool) (C : Marks) (y : ℕ)
    (N : IDs) : Prop where
  sound : ∀ i ∈ N, District.Target E B p y i
  earliest : ∀ i, District.Target E B p y i →
    (∀ j < y, C.L j → ¬District.Target E B p j i) → i ∈ N

theorem finds (g : Good E B) (l : Quay.Found E.width p C B.L y #[] M)
    (r : Frost.Found E B p C y M N) : Finds E B p C y N := by
  constructor
  · intro i h
    by_cases w : i ∈ M
    · exact g.grow (l.sound _ w (by simp))
    exact g.remote (r.sound _ h w)
  intro i t y
  rcases g.target t with e|e
  · exact r.earliest i e fun j a b h => y _ a b (g.remote h)
  exact r.prior _ (l.earliest i e fun j a b h => y _ a b (g.grow h))

abbrev Scan (X : Type) := (Bool × Frost.Settings) × Pane X

def wake (lib : Library X) (z : Scan X) : Run (Pane X × IDs) :=
  Cost.bind (Cost.extend z 0 0) fun t =>
  let q := t.1
  Cost.bind (Cost.frame (Tide.grow lib)
    ((q.1,q.2.1.1,q.2.2),(q.1.1,q.1.2.2.2.2),q.2.1.2,t.2)) fun v =>
  Cost.bind (Cost.frame Frost.select
    (v.2.1,v.1.1.1,v.1.1.2,v.1.2,v.2.2)) fun w =>
  ret (((w.2.1.1,w.1),w.2.1.2),w.2.2)

theorem wake_checked (lib : Library X) : Checked Bit (wake lib) := by
  certify_cost [Tide.grow_checked lib,Frost.select_checked]

structure Wake (lib : Library X) (E : Config) (B : Book) (p : Bool)
    (C : Marks) (d x y : ℕ) (V V' : Bank X) (H H' : Hub.Sheet ℕ)
    (N : IDs) (c : ℕ) : Prop where
  ok : OK lib E B p (C.set false y) d x V'
  head : Line.Header E.pitch E.limit H'
  log : Tags V V'
  more : Entries E B B p d x d x V V' H H' (Line.Later d)
  hits : Finds E B p C y N
  paid : c+credit lib E B p V' H'+1000*N.size ≤ 1140100 + credit lib E B p V H

end GMP.Search.Facing

