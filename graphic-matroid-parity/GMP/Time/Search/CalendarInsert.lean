import GMP.Time.Search.MirrorFirst
import GMP.Time.Search.DeckBegin

/-!
# The physical event clock and the two sources of appointments
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

structure Clock (X : Type) where
  S : Mirror.State X
  H : Hub.Sheet ℕ
  C : Marks
  R : Deck.Model
  d : ℕ
  x : ℕ

abbrev Data (X : Type) := Mirror.Pane X × Deck.Pad × Pair

def Clock.data (V : Clock X) : Data X := (Mirror.pane V.S V.H,V.R.data,V.d,V.x)
def Clock.sent (V : Clock X) := Mirror.sent V.S
def Clock.need (V : Clock X) (E : Config) (B : Book) :=
  Mirror.need E B V.d V.x V.S
def Clock.quiet (V : Clock X) := V.R.idle

def rooms (E : Config) := 2*E.pitch+3

variable {V V' : Clock X}

noncomputable def funds (lib : Library X) (E : Config) (B : Book) (V : Clock X) :=
  Mirror.credit lib E B V.S V.H+V.R.credit (rooms E)+360000*V.R.steps

def Lit (B : Book) (C : Marks) :=
  ∀ ⦃u⦄, B.U u → raw u ≠ 0 → C.H (raw u)

structure OK (lib : Library X) (E : Config) (B : Book) (V : Clock X) : Prop where
  both : Mirror.OK lib E B V.C V.d V.x V.S V.H
  deck : Deck.Good (rooms E) V.R
  bound : V.R.used ≤ B.clock
  date : V.d < E.limit
  valid : ∀ y, V.R.keys y → Line.Valid E.pitch E.limit V.d y
  light : ∀ ⦃u⦄, B.U u → raw u ≠ 0 → ¬V.C.H (raw u) →
    V.x < raw u ∧ V.R.keys (raw u)
  now : ∀ y, V.need E B (Relay.atTime V.d y) → V.R.keys y
  later : ∀ τ, V.need E B τ → Line.Later V.d τ → Line.Recorded V.H τ
  newer : Newer E B V.C V.d

theorem OK.book (w : OK lib E B V) : Good E B := w.both.book

theorem OK.lit (w : OK lib E B V) (z : V.quiet) : Lit B V.C := by
  intro u h r
  exact by_contra fun e => z _ (w.light h r e).2

theorem OK.idle (w : OK lib E B V) (z : V.quiet) :
    Mirror.idle E B V.d V.x V.S := fun y h => z y (w.now y h)

theorem Lit.newer (s : Lit B C) (E : Config) (d : ℕ) : District.Newer E B C d := by
  rintro p i j ⟨u,_,h,_,_,_,rfl,_,e,_⟩ _ n
  exact (n (s h e)).elim

theorem OK.ready (w : OK lib E B V) (z : V.quiet) (t : V.need E B τ) :
    Line.Later V.d τ := by
  have e := Relay.atTime_lt.mp (w.both.clock t)
  rcases e with e|⟨e,_⟩
  · exact e
  have q : τ = Relay.atTime V.d (ofLex τ).2 := by rw [e]; rfl
  exact (w.idle z _ (q ▸ t)).elim

end GMP.Search.Calendar

/-!
# Every newly scheduled key comes from an actual oriented contact
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

variable {V V' : Clock X}

theorem pending (l : Mirror.OK lib E B C d x S₀ H)
    (s : Mirror.need E B d x S₀ (Relay.atTime d y)) :
    ∃ p j, Edge E B p C y j ∧ Relay.HighSide E.pitch y j ∧ Relay.day E.pitch y j = d := by
  obtain ⟨p,e⟩ := s
  rcases e with h|⟨_,j,r,a,_⟩
  · obtain ⟨i,j,f,g,k⟩ := (l.bank p).gate.pending l.book h
    obtain ⟨t,rfl⟩ := Relay.time_same.mp k
    exact ⟨p,j,f,g,t⟩
  obtain ⟨f,h⟩ := l.book.join ((l.bank p).core.sound r)
  exact ⟨p,j,f,h,a⟩

theorem cold (l : Mirror.OK lib E (B.push Z u A) C d x S₀ H)
    (m : Fresh E B u) (w : Release E B C d x u)
    (s : Mirror.need E (B.push Z u A) d x S₀ (Relay.atTime d (raw u))) :
    ¬C.H (raw u) := by
  intro h
  obtain ⟨p,j,⟨v,t,g,b,q,r,c,rfl,k,i,y,z⟩,side,time⟩ := pending l s
  have e : v = u := l.book.unique g (.inr rfl) (c ▸ k) c
  subst v
  have old : B.U t := b.resolve_right (fun f => w.asleep (f ▸ i) (f ▸ y))
  have low : level t < level u := by
    rw [(l.book.typed b).code,m.typed.code]
    exact side
  have t' := (w.time old q r k i y z low).2 h
  rw [(l.book.typed b).code,m.typed.code] at t'
  exact t'.ne time.symm

theorem newer (w : Newer E B C d) (m : Fresh E B u) (hot : Bool) :
    Newer E B (Chill.set C hot (raw u)) d := by
  rintro p i j ⟨s,t,h,h',a,b,rfl,rfl,k,g,e,r⟩ v n
  rw [Chill.low] at e
  have c : raw s ≠ raw u := fun f => m.new (f ▸ k) _ h f
  exact w (p:=p) ⟨s,t,h,h',a,b,rfl,rfl,k,g,e,r⟩ v
    (fun y => n ((Chill.keep C hot c).mpr y))

end GMP.Search.Calendar

/-!
# Funding the heap and opening an empty physical clock
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

variable {V V' : Clock X}

abbrev Input := ℕ × Mirror.Input

def setup (E : Config) (kit kit' : Mini.Kit) (P : Batch) : Input :=
  (E.pitch,Mirror.shape E,(kit,kit'),P)

def start (lib : Library X) (z : Input) : Run (Data X) :=
  Cost.bind (Cost.mul 2 z.1) fun h =>
  Cost.bind (Cost.add h 3) fun n =>
  Cost.bind (Cost.frame Deck.start (z.2,n)) fun r =>
  Cost.bind (Cost.frame (Mirror.start lib) (r.2,r.1)) fun t =>
  ret (t.2,t.1,0,0)

theorem start_checked (lib : Library X) : Checked Bit (start lib) := by
  certify_cost [Deck.start_checked,Mirror.start_checked lib]

def base (E : Config) (P : Batch) := 240+37*rooms E+2*Transit.levy E P

structure Boot (lib : Library X) (E : Config) (B : Book)
    (V : Clock X) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B V
  quiet : V.quiet
  empty : ∀ i j, ¬V.sent i j
  day : V.d = 0
  cursor : V.x = 0
  clear : V.C = Muster.empty
  paid : c+funds lib E B V ≤ base E P

attribute [local irreducible] Mirror.start Deck.start

theorem start_spec (lib : Library X) (g : Good E B)
    (m : B.U = fun _ => False) (a : B.clock = 1) (l : B.L = [])
    (w : Bundle P.toList (City.Arcs E.a B.Z)) (k : Mini.Kit.Valid E.slots kit)
    (k' : Mini.Kit.Valid E.slots kit') (t : 0 < E.slots) (f : 0 < E.limit) :
    ∃ V c, start lib (setup E kit kit' P) = (V.data,c) ∧ Boot lib E B V P c := by
  obtain ⟨S,H,i,s,y⟩ := Mirror.start_spec lib g m a l w k k' t
  obtain ⟨r,d,h,p,q⟩ := Deck.start_spec (rooms E)
  let D := Deck.vacant (rooms E)
  let V : Clock X := ⟨S,H,Muster.empty,D,0,0⟩
  have z : Lit B Muster.empty := by simp [Lit,m]
  have o : OK lib E B V :=
    ⟨y.ok,d,Nat.zero_le _,f,fun i e => (h _ e).elim,fun _ a b c => (c (z a b)).elim,
      fun _ t => (y.quiet _ t).elim,fun _ t => (y.quiet _ t).elim,z.newer _ _⟩
  refine ⟨V,1+(1+((Deck.start (rooms E)).2+(i+0+1)+1)+1)+1,?_,o,h,y.empty,rfl,rfl,rfl,?_⟩
  · simp only [start,setup,Cost.bind,Cost.mul,Cost.add,Cost.frame,ret,V,D,Clock.data,
      ← show rooms E = 2*E.pitch+3 from rfl,r,s]
  have t₁ := y.paid
  simp only [funds,V,D,p,Deck.idle_steps h,base]
  omega

end GMP.Search.Calendar

/-!
# Reserving the high turn of a newly inserted scan
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

variable {V V' : Clock X}

structure ReleaseAt (E : Config) (B : Book) (V : Clock X) (u : Signal) (hot : Bool) : Prop where
  fresh : Fresh E B u
  time : Release E B (Chill.set V.C hot (raw u)) V.d V.x u
  cold : hot = false → V.x < raw u ∧ V.d < 2*level u ∧ B.clock < rooms E

def enqueue (z : (Bool × ℕ) × Deck.Pad) :=
  Cost.branch (ret z.1.1) (fun _ => ret z.2) (fun _ => Deck.push (z.2,z.1.2))

theorem enqueue_checked : Checked Bit enqueue := by certify_cost [Deck.push_checked]

def after (g : Deck.Model) (hot : Bool) (y : ℕ) := if hot then g else g.push y
def tax (E : Config) (hot : Bool) := if hot then 1 else 360027+40*Time.width (rooms E)

theorem keys (R : Deck.Model) (hot : Bool) (i y : ℕ) :
    (after R hot i).keys y ↔ hot = false ∧ y = i ∨ R.keys y := by
  cases hot <;> simp [after,Deck.keys_push]

theorem enqueue_spec (w : OK lib E B V) (r : ReleaseAt E B V u hot) :
    let g := after V.R hot (raw u)
    Deck.Good (rooms E) g ∧ g.used ≤ u.time+1 ∧
    (enqueue ((hot,raw u),V.R.data)).1 = g.data ∧
    (enqueue ((hot,raw u),V.R.data)).2+g.credit (rooms E)+360000*g.steps ≤
      tax E hot+V.R.credit (rooms E)+360000*V.R.steps := by
  have b := w.bound
  rw [← r.fresh.when] at b
  cases hot
  · obtain ⟨h,_,s⟩ := r.cold rfl
    obtain ⟨t,k⟩ := w.deck.push (w.bound.trans_lt s) (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h))
    refine ⟨t,Nat.succ_le_succ b,?_,?_⟩
    · simp only [enqueue,Cost.branch,ret,Bool.false_eq_true,ite_false,Deck.push_eq,after]
    simp only [after,enqueue,Cost.branch,ret,Bool.false_eq_true,ite_false,tax,
      Deck.Model.steps,Deck.Model.push,Multiset.card_add,Multiset.card_singleton] at k ⊢
    omega
  exact ⟨w.deck,b.trans (Nat.le_succ _),rfl,le_rfl⟩

theorem ReleaseAt.valid (r : ReleaseAt E B V u hot) (w : OK lib E B V)
    (a : hot = false) : Line.Valid E.pitch E.limit V.d (raw u) := by
  obtain ⟨h,k,_⟩ := r.cold a
  exact ⟨⟨w.date,r.fresh.typed.key⟩,by omega,by rw [← r.fresh.typed.code]; exact k⟩

end GMP.Search.Calendar

/-!
# The light invariant survives every physical insertion
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

variable {V V' : Clock X}

def stored (V : Clock X) (u : Signal) (hot : Bool) (S : Mirror.State X)
    (H : Hub.Sheet ℕ) : Clock X :=
  ⟨S,H,Chill.set V.C hot (raw u),after V.R hot (raw u),V.d,V.x⟩

theorem ReleaseAt.unlit (r : ReleaseAt E B V u hot)
    (a : raw u ≠ 0) (b : ¬(Chill.set V.C hot (raw u)).H (raw u)) :
    hot = false ∧ V.x < raw u := by
  have n : hot = false := Bool.eq_false_iff.mpr (fun t => b ((Chill.mark _ _ a).mpr t))
  exact ⟨n,(r.cold n).1⟩

theorem inserted (w : OK lib E B V) (r : ReleaseAt E B V u hot)
    (e : Mirror.Insertion lib E B (B.push Z u A) (Chill.set V.C hot (raw u))
      V.d V.x V.S S₁ V.H H u A P c) :
    OK lib E (B.push Z u A) (stored V u hot S₁ H) := by
  obtain ⟨d,b,_⟩ := enqueue_spec w r
  refine ⟨e.ok,d,b,w.date,?_,?_,?_,?_,
    (newer w.newer r.fresh hot).push w.book r.fresh r.time Z A⟩
  · intro y h
    rcases (keys _ _ _ _).mp h with ⟨a,rfl⟩|h
    · exact r.valid w a
    exact w.valid _ h
  · rintro t (l|rfl) k n
    · have p : raw t ≠ raw u := fun eq => r.fresh.new (eq ▸ k) _ l eq
      have h := w.light l k (fun y => n ((Chill.keep _ _ p).mpr y))
      exact ⟨h.1,(keys _ _ _ _).mpr (.inr h.2)⟩
    obtain ⟨a,b⟩ := r.unlit k n
    exact ⟨b,(keys _ _ _ _).mpr (.inl ⟨a,rfl⟩)⟩
  · intro y h
    apply (keys _ _ _ _).mpr
    rcases e.more.more _ h with l|⟨_,p⟩
    · exact .inr (w.now _ l)
    change y = raw u at p
    subst y
    have n : raw u ≠ 0 := (e.ok.valid h).2.1
    exact .inl ⟨(r.unlit n (cold e.ok r.fresh r.time h)).1,rfl⟩
  intro τ h y
  rcases e.more.more _ h with l|⟨l,_⟩
  · exact e.more.prior _ (w.later _ l y)
  exact l

end GMP.Search.Calendar

/-!
# Installing high appointments and uploading the two streams
-/

namespace GMP.Search.Calendar

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Transit (Log Legal)
open Press (IDs)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : City.State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {X : Type} {lib : Library X} {hot : Bool} {M N : IDs} {kit : Mini.Kit}

variable {H₀ : Hub.Sheet ℕ} {K K₀ K' : Relay.Stamp → Prop}
  {S₀ S₁ : Mirror.State X} {R₀ R₁ : Deck.Model} {kit' : Mini.Kit}

variable {V V' : Clock X}

abbrev Load (X : Type) := Mirror.EntryInfo × (Tickets × Batch) × Data X

def fill (E : Config) (hot : Bool) (V : Clock X) (u : Signal)
    (A : Tickets) (P : Batch) : Load X :=
  ((Mirror.shape E,hot,Mirror.name u),(A,P),V.data)

def upload (lib : Library X) (z : Load X) : Run (Data X) :=
  let g := z.2.2
  Cost.bind (Cost.frame (Mirror.upload lib)
    (((z.1.2.1,z.1.2.2.2.2),g.2),z.1,z.2.1,g.1)) fun r =>
  Cost.bind (Cost.frame enqueue ((r.2,r.1.2.2),r.1.1,r.1.2.1)) fun t =>
  ret (t.1.1,t.2,t.1.2)

theorem upload_checked (lib : Library X) : Checked Bit (upload lib) := by
  certify_cost [Mirror.upload_checked lib,enqueue_checked]

def rate (lib : Library X) (E : Config) (A : Tickets) (P : Batch) (hot : Bool) :=
  2+Mirror.rate lib E A P+tax E hot

structure Insertion (lib : Library X) (E : Config) (B B' : Book)
    (V V' : Clock X) (hot : Bool) (u : Signal) (A : Tickets) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B' V'
  day : V'.d = V.d
  cursor : V'.x = V.x
  marks : V'.C = Chill.set V.C hot (raw u)
  log : V'.sent = V.sent
  quiet : hot = true → V.quiet → V'.quiet
  paid : c+funds lib E B' V' ≤ rate lib E A P hot + funds lib E B V

attribute [local irreducible] Mirror.upload enqueue

theorem upload_spec (w : OK lib E B V) (r : ReleaseAt E B V u hot)
    (e : Entry E.a u B.Z #[] #[] Z A P) :
    ∃ V' c, upload lib (fill E hot V u A P) = (V'.data,c) ∧
      Insertion lib E B (B.push Z u A) V V' hot u A P c := by
  obtain ⟨S,H,i,s,k⟩ := Mirror.upload_spec w.both r.fresh e r.time
  obtain ⟨_,_,t,l⟩ := enqueue_spec w r
  let j := (enqueue ((hot,raw u),V.R.data)).2
  refine ⟨stored V u hot S H,i+(j+0+1)+1,?_,inserted w r k,rfl,rfl,rfl,k.log,?_,?_⟩
  · simp only [Mirror.fill,Mirror.name] at s
    simp only [upload,fill,Mirror.name,Clock.data,stored,Cost.bind,Cost.frame,ret,s,t,j]
  · rintro h q
    subst hot
    exact q
  have a := k.paid
  simp only [funds,rate,j,stored]
  omega

end GMP.Search.Calendar

