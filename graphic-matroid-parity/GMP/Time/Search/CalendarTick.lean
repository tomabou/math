import GMP.Time.Search.CalendarInsert

/-!
# No current-day appointments are made by a low scan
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

def wake (lib : Library X) (z : Frost.Settings × Data X) : Run (Data X × IDs) :=
  Cost.bind (Cost.frame (Mirror.wake lib) (z.2.2,z.1,z.2.1)) fun t =>
  ret ((t.2.1,t.1),t.2.2)

theorem wake_checked (lib : Library X) : Checked Bit (wake lib) := by
  certify_cost [Mirror.wake_checked lib]

def rise (V : Clock X) (S : Mirror.State X) (H : Hub.Sheet ℕ) (y : ℕ) : Clock X :=
  {V with S := S, H := H, C := V.C.set false y}

theorem risen (w : OK lib E B V) (t : V.quiet)
    (e : Mirror.Wake lib E B V.C V.d V.x y V.S S₁ V.H H M c) :
    OK lib E B (rise V S₁ H y) := by
  have s : Lit B (V.C.set false y) := w.lit t
  refine ⟨e.ok,w.deck,w.bound,w.date,w.valid,fun _ h p n => (n (s h p)).elim,
    ?_,?_,s.newer _ _⟩
  · intro i h
    rcases e.more.more _ h with r|⟨_,r⟩
    · exact w.now _ r
    exact (lt_irrefl V.d r).elim
  intro τ h a
  rcases e.more.more _ h with r|r
  · exact e.more.prior _ (w.later _ r a)
  exact r.1

structure Wake (lib : Library X) (E : Config) (B : Book) (V V' : Clock X)
    (y : ℕ) (N : IDs) (c : ℕ) : Prop where
  ok : OK lib E B V'
  quiet : V'.quiet
  day : V'.d = V.d
  cursor : V'.x = V.x
  marks : V'.C = V.C.set false y
  log : V'.sent = V.sent
  hits : Mirror.Finds E B V.C y N
  paid : c+funds lib E B V'+990*N.size ≤ 2280208+funds lib E B V

attribute [local irreducible] Mirror.wake

theorem wake_spec (w : OK lib E B V) (t : V.quiet) (m : B.U u) (b : raw u ≠ 0)
    (a : Stall.Last V.C (raw u)) (r : V.d ≤ 2*level u) :
    ∃ V' N c, wake lib (Frost.setup E u,V.data) = ((V'.data,N),c) ∧
      Wake lib E B V V' (raw u) N c := by
  obtain ⟨S,H,N,i,q,k⟩ := Mirror.wake_spec w.both m b a r
  refine ⟨rise V S H (raw u),N,i+0+1,?_,risen w t k,t,rfl,rfl,rfl,k.log,k.hits,?_⟩
  · simp only [wake,rise,Clock.data,Cost.bind,Cost.frame,q,ret]
  have := k.paid
  simp only [funds,rise]
  omega

end GMP.Search.Calendar

/-!
# Transferring every due key from the global header to the sorted day deck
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

def install (V : Clock X) (S : Mirror.State X) (H : Hub.Sheet ℕ) (T : Deck.Model)
    (f : ℕ) : Clock X := ⟨S,H.reset f,V.C,T,f,0⟩

theorem current (w : OK lib E B V) (z : V.quiet)
    (a : Mirror.Dawn lib E B V.C V.d V.x f V.S S₁ V.H H c) :
    ∀ τ, Mirror.need E B f 0 S₁ τ → Line.Recorded H τ := by
  intro τ t
  rcases a.more.more _ t with t|t
  · exact a.more.prior _ (w.later _ t (w.ready z t))
  exact t.1

theorem installed (w : OK lib E B V) (z : V.quiet)
    (a : Mirror.Dawn lib E B V.C V.d V.x f V.S S₁ V.H H c)
    (v : f < E.limit) (t : Deck.Good (rooms E) R₀)
    (l : ∀ x, R₀.keys x ↔ x ∈ H.rows f) (k : R₀.used = V.R.used) :
    OK lib E B (install V S₁ H R₀ f) := by
  have h := w.lit z
  have r := current w z a
  refine ⟨{a.ok with head := Deck.header_reset a.ok.head v},t,k.symm ▸ w.bound,v,
    fun _ p => a.ok.head.static ((l _).mp p),fun _ e d n => (n (h e d)).elim,
    fun _ p => (l _).mpr (r _ p),?_,h.newer _ _⟩
  intro τ g m
  exact (Tray.erased _ _ _ _).mpr ⟨ne_of_lt m,r τ g⟩

abbrev DawnInput (X : Type) := (Pair × ℕ) × Data X

def dawn (lib : Library X) (z : DawnInput X) : Run (Data X) :=
  let g := z.2
  Cost.bind (Cost.frame (Mirror.dawn lib)
    (((z.1.2,z.1.1.1),g.2.1),z.1.1,g.1)) fun t =>
  Cost.bind (Cost.frame Deck.commence ((t.2.1,t.1.1.2),t.1.1,t.2.2,t.1.2)) fun p =>
  ret ((p.1.1,p.2.1),p.2.2,p.1.2,0)

theorem dawn_checked (lib : Library X) : Checked Bit (dawn lib) := by
  certify_cost [Mirror.dawn_checked lib,Deck.begin_checked]

def fee (r : ℕ) := 238910+3968*r

structure Dawn (lib : Library X) (E : Config) (B : Book)
    (V V' : Clock X) (f r c : ℕ) : Prop where
  ok : OK lib E B V'
  day : V'.d = f
  cursor : V'.x = 0
  marks : V'.C = V.C
  prior : Mini.Local.Included V.sent V'.sent
  paid : c+funds lib E B V' ≤ fee r+funds lib E B V

end GMP.Search.Calendar

/-!
# Paying for the stable radix deck and all its remaining steps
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

attribute [local irreducible] Mirror.dawn Deck.commence

theorem dawn_eq
    (s : Mirror.dawn lib ((f,E.limit),Mirror.pane V.S V.H) =
      (Mirror.pane S₁ H,i))
    (t : Deck.commence ((r,f),H.data,V.R.data) =
      (((H.reset f).data,R₀.data),j)) :
    dawn lib (((f,E.limit),r),V.data) = ((install V S₁ H R₀ f).data,i+(j+0+1)+1) := by
  simp only [Mirror.pane] at s
  simp only [dawn,Clock.data,install,Cost.bind,Cost.frame,ret,Mirror.pane,s,t]

theorem dawn_spec (w : OK lib E B V) (z : V.quiet)
    (v : V.d < f) (l : f < E.limit)
    (m : District.Range E B V.C V.d f) (p : 0 < r) (a : E.limit ≤ Radix.limit r) :
    ∃ V' c, dawn lib (((f,E.limit),r),V.data) = (V'.data,c) ∧
      Dawn lib E B V V' f r c := by
  obtain ⟨S,H,i,s,h⟩ := Mirror.dawn_spec w.both v l (w.idle z) m
  obtain ⟨R,j,t,_,b,q,k,o,_,d,e⟩ := Deck.begin_spec h.ok.head w.deck z l p a
  refine ⟨_,_,dawn_eq s t,installed w z h l b q k,rfl,rfl,rfl,h.prior,?_⟩
  have g := h.paid
  simp only [install,funds,Mirror.credit,Facing.credit,Tide.onHold,fee,o] at g ⊢
  omega

end GMP.Search.Calendar

/-!
# Catching the first turn of every currently unprocessed report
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

theorem OK.required (w : OK lib E B V) (e : V.sent i j)
    (a : Relay.day E.pitch i j = V.d) (x : V.x < i) :
    V.need E B (Relay.atTime V.d i) := by
  obtain ⟨p,h⟩ := e
  rcases h with h|h
  · have t := ((w.both.bank p).gate.sent h).2
    rw [Relay.due,a,Relay.atTime_le] at t
    omega
  exact ⟨p,.inr ⟨rfl,j,h,a,x⟩⟩

theorem OK.turn (w : OK lib E B V) (e : V.sent i j)
    (a : Relay.day E.pitch i j = V.d) (x : V.x < i) : V.R.keys i :=
  w.now i (w.required e a x)

theorem OK.past (w : OK lib E B V) (z : V.quiet) (e : V.sent i j)
    (a : Relay.day E.pitch i j = V.d) : i ≤ V.x :=
  le_of_not_gt (fun t => z _ (w.turn e a t))

theorem OK.first (w : OK lib E B V) (k : Deck.Pop (rooms E) V.R R₀ y c) :
    Mirror.first E B V.d V.x V.S y := fun i q => k.least i (w.now _ q)

theorem OK.after (w : OK lib E B V) (k : Deck.Pop (rooms E) V.R R₀ y c)
    (q : V.need E B (Relay.atTime V.d i)) (r : i ≠ y) : R₀.keys i :=
  ((k.keys _).mp (w.now _ q)).resolve_left r

def drop (V : Clock X) (R : Deck.Model) : Clock X := {V with R := R}

theorem dropped (w : OK lib E B V) (k : Deck.Pop (rooms E) V.R R₀ y c)
    (q : y ≤ V.x) : OK lib E B (drop V R₀) := by
  refine ⟨w.both,k.good,k.clear.symm ▸ w.bound,w.date,fun _ h => w.valid _ (k.before h),
    ?_,?_,w.later,w.newer⟩
  · intro u h r b
    obtain ⟨s,l⟩ := w.light h r b
    exact ⟨s,((k.keys _).mp l).resolve_left (by omega)⟩
  intro i l
  change V.need E B (Relay.atTime V.d i) at l
  have t := Relay.atTime_lt.mp (w.both.clock l)
  exact w.after k l (by omega)

def strike (V : Clock X) (S : Mirror.State X) (H : Hub.Sheet ℕ)
    (R : Deck.Model) (y : ℕ) : Clock X :=
  ⟨S,H,V.C.set true y,R,V.d,y⟩

end GMP.Search.Calendar

/-!
# Exact coverage after processing one key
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

theorem struck (w : OK lib E B V) (k : Deck.Pop (rooms E) V.R R₀ y i)
    (e : Mirror.Pulse lib E B V.C V.d V.x y V.S S₁ V.H H q c) :
    OK lib E B (strike V S₁ H R₀ y) := by
  refine ⟨e.ok,k.good,k.clear.symm ▸ w.bound,w.date,
    fun _ h => w.valid _ (k.before h),?_,?_,?_,w.newer.next y⟩
  · intro u a p t
    have l := (w.light a p (fun h => t (.inl h))).2
    have n : raw u ≠ y := fun h => t (.inr h)
    exact ⟨lt_of_le_of_ne (k.least _ l) n.symm,((k.keys _).mp l).resolve_left n⟩
  · intro j h
    change Mirror.need E B V.d y S₁ (Relay.atTime V.d j) at h
    have a := Relay.atTime_lt.mp (e.ok.clock h)
    rcases e.more.more _ h with m|⟨_,m⟩
    · exact w.after k m (by omega)
    exact (lt_irrefl V.d m).elim
  intro τ h d
  rcases e.more.more _ h with m|m
  · exact e.more.prior _ (w.later _ m d)
  exact m.1

structure Segment (E : Config) (V V' : Clock X) (q : Edges) : Prop where
  day : V'.d = V.d
  advance : V.x ≤ V'.x
  low : V'.C.L = V.C.L
  prior : Mini.Local.Included V.sent V'.sent
  made : ∀ ⦃i j⦄, V'.sent i j → V.sent i j ∨ V.x < i
  letters : ∀ i j, (i,j) ∈ q ↔ V'.sent i j ∧ Relay.day E.pitch i j = V.d ∧
    V.x < i ∧ i ≤ V'.x
  high : ∀ i j, (i,j) ∈ q → i = V'.x

theorem Segment.drop (E : Config) (V : Clock X) (R : Deck.Model) :
    Segment E V (Calendar.drop V R) #[] := by
  refine ⟨rfl,le_rfl,rfl,fun _ _ h => h,fun _ _ h => .inl h,?_,by simp⟩
  intro i j
  simp only [Array.not_mem_empty,Calendar.drop]
  exact iff_of_false id (fun h => h.2.2.1.not_ge h.2.2.2)

end GMP.Search.Calendar

/-!
# A complete scalar step advances one position of the merged deck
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

theorem Segment.strike (w : OK lib E B V) (k : Deck.Pop (rooms E) V.R R₀ y i)
    (v : V.x < y) (e : Mirror.Pulse lib E B V.C V.d V.x y V.S S₁ V.H H q c) :
    Segment E V (Calendar.strike V S₁ H R₀ y) q := by
  refine ⟨rfl,v.le,rfl,e.prior,?_,?_,fun i j h => ((e.hits i j).mp h).2.1⟩
  · intro i j h
    rcases e.made (i:=i) (j:=j) h with h|⟨rfl,_⟩
    · exact .inl h
    exact .inr v
  intro i j
  rw [e.hits]
  constructor
  · rintro ⟨h,rfl,t⟩
    exact ⟨h,t,v,le_rfl⟩
  rintro ⟨h,t,a,b⟩
  refine ⟨h,?_,t⟩
  rcases e.made h with h|h
  · exact le_antisymm b (k.least _ (w.turn h t a))
  exact h.1

abbrev Request (X : Type) := Pair × Data X
abbrev Reply (X : Type) := Data X × ℕ × Edges

def request (E : Config) (V : Clock X) : Request X := ((E.pitch,E.limit),V.data)

abbrev Drawn (X : Type) := (Pair × Mirror.Pane X × Pair) × Deck.Pad × ℕ

def skip (z : Drawn X) : Run (Reply X) :=
  Cost.bind (Cost.extend z 0 (0,0)) fun t =>
  ret ((t.1.1.2.1,t.1.2.1,t.1.1.2.2),t.1.2.2,t.2)

def serve (lib : Library X) (z : Drawn X) : Run (Reply X) :=
  let d := z.1.2.2.1
  let y := z.2.2
  Cost.bind (Cost.frame (Mirror.pulse lib) ((z.2.1,d,y),(z.1.1,d,y),z.1.2.1)) fun t =>
  ret ((t.2.1,t.1),t.1.2.2,t.2.2)

def choose (lib : Library X) (z : Drawn X) : Run (Reply X) :=
  Cost.branch (Cost.le z.2.2 z.1.2.2.2) (fun _ => skip z) (fun _ => serve lib z)

def tick (lib : Library X) (z : Request X) : Run (Reply X) :=
  Cost.bind (Cost.frame Deck.pick ((z.1,z.2.1,z.2.2.2),z.2.2.1)) (choose lib)

theorem skip_checked : Checked Bit (skip (X:=X)) := by certify_cost
theorem serve_checked (lib : Library X) : Checked Bit (serve lib) := by
  certify_cost [Mirror.pulse_checked lib]
theorem choose_checked (lib : Library X) : Checked Bit (choose lib) := by
  certify_cost [skip_checked (X:=X),serve_checked lib]
theorem tick_checked (lib : Library X) : Checked Bit (tick lib) := by
  certify_cost [Deck.pick_checked,choose_checked lib]

end GMP.Search.Calendar

/-!
# The exact scalar executions of the merged deck step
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

attribute [local irreducible] Deck.pick Mirror.pulse

theorem tick_skip (lib : Library X) (E : Config) (a : y ≤ V.x)
    (r : Deck.pick V.R.data = ((R₀.data,y),c)) :
    tick lib (request E V) = (((drop V R₀).data,y,#[]),c+5) := by
  simp only [tick,request,Clock.data,drop,Cost.bind,Cost.frame,r,choose,Cost.branch,
    Cost.le,a,decide_true,ite_true,skip,Cost.extend,Cost.alloc,Array.replicate_zero,ret]

theorem tick_serve (a : V.x < y) (r : Deck.pick V.R.data = ((R₀.data,y),i))
    (s : Mirror.pulse lib (Mirror.turn E V.d y V.S V.H) = ((Mirror.pane S₁ H,q),j)) :
    tick lib (request E V) = (((strike V S₁ H R₀ y).data,y,q),i+(1+(j+0+1)+1)+1) := by
  simp only [Mirror.turn] at s
  simp only [tick,request,Clock.data,strike,Cost.bind,Cost.frame,r,choose,Cost.branch,
    Cost.le,not_le.mpr a,decide_false,Bool.false_eq_true,ite_false,serve,s,ret]

structure Step (lib : Library X) (E : Config) (B : Book) (V V' : Clock X)
    (y : ℕ) (q : Edges) (c : ℕ) : Prop where
  ok : OK lib E B V'
  positive : y ≠ 0
  covered : Segment E V V' q
  decrease : V'.R.steps+1 = V.R.steps
  paid : c+funds lib E B V'+980*q.size+85000 ≤ funds lib E B V

theorem tick_spec (w : OK lib E B V) :
    V.quiet ∧ tick lib (request E V) = ((V.data,0,#[]),13) ∨
    ∃ V' y q c, tick lib (request E V) = ((V'.data,y,q),c) ∧ Step lib E B V V' y q c := by
  rcases w.deck.extract with ⟨z,s⟩|⟨y,R,i,t,k⟩
  · exact .inl ⟨z,tick_skip _ _ (Nat.zero_le _) s⟩
  have p := w.deck.positive _ k.mem
  have h₁ := k.steps
  have h₂ := k.charged
  right
  rcases le_or_gt y V.x with h|h
  · refine ⟨_,_,_,_,tick_skip _ _ h t,dropped w k h,p,Segment.drop ..,h₁,?_⟩
    simp only [funds,drop,Array.size_empty]
    omega
  obtain ⟨S,H,q,j,s,e⟩ :=
    Mirror.pulse_spec w.both (w.valid _ k.mem) h (w.first k) w.newer
  refine ⟨_,_,_,_,tick_serve h t s,struck w k e,p,Segment.strike w k h e,h₁,?_⟩
  have h₃ := e.paid
  simp only [funds,strike]
  omega

end GMP.Search.Calendar

