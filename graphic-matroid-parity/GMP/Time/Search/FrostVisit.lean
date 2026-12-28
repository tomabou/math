import GMP.Time.Search.TransitLaunch

/-!
# Reading original terminals from fresh low marks
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

def pick (z : ℕ × Pair) : Run (Bool × ℕ) :=
  Cost.bind (Street.index.unrank (z.2.1,z.1)) fun t =>
  Cost.bind (Cost.le t.1.2.2 0) fun a =>
  Cost.bind (Cost.le t.1.2.1 z.2.2) fun b =>
  Cost.bind (Cost.conj a b) fun c =>
  ret (c,t.1.2.1)

theorem pick_expr : Expr Bit pick := by certify_cost [Street.index.unranked]

def named (E : Config) (j i : ℕ) :=
  (pick (j,E.radius,E.bound)).1 = (true,i)

theorem pick_cost (j b n : ℕ) : (pick (j,b,n)).2 ≤ 807 := by
  have h := (Street.index.unrank_le (b,j)).trans Street.index_cost
  simp only [pick,Cost.bind,Cost.le,Cost.conj,ret]
  omega

theorem terminal (g : Good E B) (m : B.U u) :
    named E (E.pin u) i ↔ raw u = 0 ∧ u.id = i := by
  have t : (Street.index.unrank (E.radius,E.pin u)).1 = u.pin.raw :=
    Street.index.inverse _ _ g.wide.pos (g.wide.pole m)
  simp only [named,pick,Cost.bind,t,City.Signal.pin,Pin.raw,Cost.le,Cost.conj,ret,
    Nat.le_refl,decide_true,Bool.true_and,Prod.mk.injEq,decide_eq_true_eq,
    (g.typed m).target]

theorem named_spec (g : Good E B) (w : (net E B p).on j) :
    named E j i ↔ ∃ u, B.U u ∧ j = E.pin u ∧ raw u = 0 ∧ u.id = i := by
  constructor
  · obtain ⟨α,h,a,rfl⟩ := w
    rcases h with ⟨u,l,rfl⟩ | ⟨k,_,h⟩
    · exact fun d => ⟨u,l,rfl,(terminal g l).mp d⟩
    have t : (Street.index.unrank (E.radius,address E.radius α)).1 = α.raw :=
      Street.index.inverse _ _ g.wide.pos a
    have e : ¬α.raw.1.2.2 ≤ 0 := by cases α <;> simp_all only [Site.live,Pin.raw] <;> omega
    simp only [named,pick,Cost.bind,t,Cost.le,Cost.conj,ret,e,decide_false,Bool.false_and,
      Prod.mk.injEq,Bool.false_eq_true,false_and,false_implies]
  rintro ⟨u,m,rfl,t⟩
  exact (terminal g m).mpr t

end GMP.Search.Frost

/-!
# Filtering original terminals in linear time
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

abbrev Data := Pair × IDs

def extract (z : ℕ × Data) : Run Data :=
  Cost.bind (pick (z.1,z.2.1)) fun t =>
  Cost.branch (ret t.1)
    (fun _ => Cost.frame Cost.appendCell (z.2.1,z.2.2,t.2))
    (fun _ => ret z.2)

theorem extract_checked : Checked Bit extract := by
  certify_cost [pick_expr,Pouch.appendA .index]

def scan := Each.run extract 0

theorem scan_checked : Checked Bit scan := Each.checked .index extract_checked _

variable {z : Array ℕ} {M M' N : IDs} {L : List ℕ}

attribute [local irreducible] pick

theorem extract_spec (E : Config) (M : IDs) (j : ℕ) :
    ∃ M' c, extract (j,(E.radius,E.bound),M) = (((E.radius,E.bound),M'),c) ∧
      (∀ i, i ∈ M' ↔ i ∈ M ∨ named E j i) ∧ M'.size ≤ M.size+1 ∧ c ≤ 813 := by
  have h := pick_cost j E.radius E.bound
  generalize e : pick (j,E.radius,E.bound) = t at h
  obtain ⟨⟨p,x⟩,c⟩ := t
  change c ≤ 807 at h
  cases p
  · exact ⟨M,c+1+1,by rw [extract,e]; rfl,by simp [named,e],by omega,by omega⟩
  exact ⟨M.push x,c+5+1,by rw [extract,e]; rfl,
    by simp [Array.mem_push,named,e,eq_comm],by simp,by omega⟩

theorem sequence (E : Config) (M : IDs) (L : List ℕ) :
    ∃ N c, Each.applyAll extract L ((E.radius,E.bound),M) = (((E.radius,E.bound),N),c) ∧
      (∀ i, i ∈ N ↔ i ∈ M ∨ ∃ j ∈ L, named E j i) ∧
      N.size ≤ M.size + L.length ∧ c ≤ 814*L.length := by
  induction L generalizing M with
  | nil => exact ⟨M,0,rfl,by simp,by simp,by simp⟩
  | cons j l ih =>
    obtain ⟨M',a,w,u,r,h⟩ := extract_spec E M j
    obtain ⟨N,c,g,v,s,k⟩ := ih M'
    refine ⟨N,a+c+1,?_,?_,?_,?_⟩
    · rw [Each.applyAll,w]
      simp only [Cost.bind,g]
    · intro i
      rw [v,u]
      simp [or_and_right,exists_or,or_assoc]
    · rw [List.length_cons]
      omega
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem scan_spec (E : Config) (M z : IDs) :
    ∃ N c, scan (z,(E.radius,E.bound),M) = ((z,(E.radius,E.bound),N),c) ∧
      (∀ i, i ∈ N ↔ i ∈ M ∨ ∃ j ∈ z, named E j i) ∧
      N.size ≤ M.size + z.size ∧ c ≤ 4+817*z.size := by
  obtain ⟨N,c,e,h,w,v⟩ := sequence E M z.toList
  simp at h w v
  refine ⟨N,4+3*z.size+c,?_,h,w,by omega⟩
  rw [scan,Each.run_eq,e]
  simp only [Prod.mk.injEq,true_and]
  omega

end GMP.Search.Frost

/-!
# First contact with an original terminal along the relay network
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

variable {M N : IDs}

structure Found (E : Config) (B : Book) (p : Bool) (C : Marks) (y : ℕ)
    (M N : IDs) : Prop where
  prior : ∀ i ∈ M, i ∈ N
  sound : ∀ i ∈ N, i ∉ M → Remote E B p y i
  earliest : ∀ i, Remote E B p y i →
    (∀ j < y, C.L j → ¬Remote E B p j i) → i ∈ N

def Both (D : System) (T : Links) (r y : ℕ) (V V' : Log) :=
  Hub.Low D T V.port.low ∧ Hub.Low D (Hub.Extend T r y) V'.port.low

theorem cannot_exit (g : Good E B) (m : B.U u) (k : B.U v) (s : raw u = 0)
    (t : raw v ≠ 0) (e : (net E B p).reaches (E.pin u) (E.pin v)) : point u = !p := by
  by_contra l
  have d : point u = p := by cases p <;> cases c : point u <;> simp_all
  rcases _root_.Relation.ReflTransGen.cases_head e with h|⟨j,h,_⟩
  · exact t ((g.inj m k h) ▸ s)
  exact no_exit g.names g.wide m d h

theorem delta_remote (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (e : point u = p) (z : Both (net E B p) (sinks E B p C) (E.pin u) (raw u) V V')
    (w : Hub.Delta V.port.low V'.port.low j) (h : named E j i) :
    Remote E B p (raw u) i := by
  obtain ⟨y,t,k,r⟩ := z.2.legal w.2
  obtain ⟨v,m',rfl,v₀,o⟩ := (named_spec g y).mp h
  rcases k with a|⟨rfl,_⟩
  · exact ((z.1.least r a).1 w.1).elim
  exact ⟨v,u,m',m,cannot_exit g m' m v₀ b r,e,v₀,rfl,o,r⟩

theorem remote_delta (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (a : Stall.Last C (raw u)) (z : Both (net E B p) (sinks E B p C) (E.pin u) (raw u) V V')
    (r : Remote E B p (raw u) i)
    (e : ∀ j < raw u, C.L j → ¬Remote E B p j i) :
    ∃ j, Hub.Delta V.port.low V'.port.low j ∧ named E j i := by
  obtain ⟨v,t,m',o,d,s,k,y,w,r⟩ := r
  have h : u = t := g.unique m o b y.symm
  subst t
  refine ⟨E.pin v,⟨?_,(z.2.least r (.inr ⟨rfl,rfl⟩)).1⟩,(terminal g m').mpr ⟨k,w⟩⟩
  by_contra l
  obtain ⟨_,j,⟨t,o,f,_,c,rfl,_⟩,r'⟩ := z.1.legal l
  exact e (raw t) (a _ c) c ⟨v,t,m',o,d,f,k,rfl,w,r'⟩

end GMP.Search.Frost

/-!
# Activating a low terminal and collecting the newly reachable originals
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

variable {M N : IDs} {z : Array ℕ}

theorem collect (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (e : point u = p) (a : Stall.Last C (raw u))
    (l : Legal E B p C d x V) (l' : Legal E B p (C.set false (raw u)) d x V')
    (t : Relay.Change (net E B p) V.port.web (E.pin u) (raw u)
      V.port.low V'.port.low q z)
    (f : ∀ i, i ∈ N ↔ i ∈ M ∨ ∃ j ∈ z, named E j i) :
    Found E B p C (raw u) M N := by
  have r := l'.system.state.low
  rw [sink_on g m b e] at r
  have w : Both (net E B p) (sinks E B p C) (E.pin u) (raw u) V V' :=
    ⟨l.system.state.low,r⟩
  refine ⟨fun i h => (f i).mpr (.inl h),?_,?_⟩
  · intro i h k
    obtain ⟨j,h',k'⟩ := ((f i).mp h).resolve_left k
    exact delta_remote g m b e w ((t.fresh _).mp h') k'
  intro i y k
  obtain ⟨j,h',k'⟩ := remote_delta g m b a w y k
  exact (f i).mpr (.inr ⟨j,(t.fresh _).mpr h',k'⟩)

abbrev Fields := Pair × Pair
abbrev Name := Bool × Pair
abbrev Settings := Fields × Name
abbrev Form := Settings × Transit.View × IDs

def setup (E : Config) (u : Signal) : Settings :=
  (((E.radius,E.bound),E.pitch,E.limit),point u,u.id,raw u)

def ask (E : Config) (u : Signal) (V : Log) (H : Hub.Sheet ℕ) (M : IDs) : Form :=
  (setup E u,Transit.book V H,M)

def awake (x : Form) : Run (Transit.View × IDs) :=
  let z := x.1
  Cost.bind (Transit.slot (z.1.1.1,z.2.1,z.2.2.1)) fun j =>
  Cost.bind (Street.index.size z.1.1.1) fun k =>
  Cost.bind (Cost.frame Line.awaken
    ((z.1.1,x.2.2),((k,z.1.2),j,z.2.2.2),x.2.1)) fun t =>
  Cost.bind (Cost.frame scan (t.2.1,t.2.2,t.1)) fun q =>
  ret (q.1,q.2.2.2)

theorem awake_checked : Checked Bit awake := by
  certify_cost [Transit.slot_expr,Street.index.sized,Line.awaken_checked,scan_checked]

structure Done (E : Config) (B : Book) (p : Bool) (C : Marks) (d x y : ℕ) (V V' : Log)
    (H H' : Hub.Sheet ℕ) (M N : IDs) (c : ℕ) : Prop where
  ok : Legal E B p (C.set false y) d x V'
  head : Line.Header E.pitch E.limit H'
  more : Transit.Arrivals E B B p V V' d x d x (Line.Later d) H H'
  log : V'.sent = V.sent
  hits : Found E B p C y M N
  fee : c+Transit.funds E B p V'+Tide.onHold E.limit H'+1000*N.size ≤
    1002000+Transit.funds E B p V+Tide.onHold E.limit H+1000*M.size

end GMP.Search.Frost

/-!
# Charging low activation to released arc credits
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

variable {M N : IDs}

attribute [local irreducible] Transit.slot Line.awaken scan

theorem awake_spec (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (e : point u = p) (a : Stall.Last C (raw u)) (r : d ≤ 2*level u)
    (l : Legal E B p C d x V) (h : Line.Header E.pitch E.limit H) (M : IDs) :
    ∃ V' H' N c, awake (ask E u V H M) = ((Transit.book V' H',N),c) ∧
      Done E B p C d x (raw u) V V' H H' M N c := by
  obtain ⟨Y,H',q,z,i,s,j,k,t,w,f₁,f₂,f₃,f₄,f₅⟩ :=
    Line.awaken_later h l.system (g.safe _) (g.wake m b a r p x)
      (d:=d) (by rw [← (g.typed m).code]; exact r)
  obtain ⟨N,j₀,r₀,t₀,g₁,g₂⟩ := scan_spec E M z
  obtain ⟨a₁,a₂⟩ := Transit.slot_spec E u
  have a₃ := (Street.index.size_le E.radius).trans Street.index_cost
  rw [← sink_on g m b e] at j
  let Y' : Log := ⟨Y,V.sent⟩
  have y : Legal E B p (C.set false (raw u)) d x Y' := ⟨j,l.sent⟩
  let c := (Transit.slot (E.radius,point u,u.id)).2 +
    ((Street.index.size E.radius).2 + (i+(j₀+0+1)+1)+1)+1
  refine ⟨Y',H',N,c,?_,y,k,t,rfl,collect g m b e a l y w t₀,?_⟩
  · have e₀ : (Street.index.size E.radius).1 = (net E B p).count := rfl
    simp only [Line.enrollmentLow] at s
    simp only [awake,ask,setup,Transit.book,Cost.bind,Cost.frame,ret,a₁,e₀,s,r₀,Y',c]
  simp only [Transit.funds,Transit.cost,Tide.onHold,Line.debt,Y',c]
  omega

theorem skip_spec (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (e : point u ≠ p) (l : Legal E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (M : IDs) :
    Done E B p C d x (raw u) V V H H M M 0 := by
  refine ⟨⟨?_,l.sent⟩,h,⟨fun _ h => h,fun _ h => .inl h⟩,
    rfl,⟨fun _ h => h,fun _ h f => (f h).elim,?_⟩,by omega⟩
  · rw [sink_off g m e]
    exact l.system
  rintro i ⟨_,v,_,t,_,f,_,w,_⟩ _
  exact (e ((g.unique m t b w.symm).symm ▸ f)).elim

end GMP.Search.Frost

/-!
# Only the sink orientation receives a new low mark
-/

namespace GMP.Search.Frost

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

variable {V V' : Log}

def select (x : Bool × Form) : Run (Transit.View × IDs) :=
  Cost.branch (ret x.1)
    (fun _ => Cost.branch (ret x.2.1.2.1) (fun _ => awake x.2) (fun _ => ret x.2.2))
    (fun _ => Cost.branch (ret x.2.1.2.1) (fun _ => ret x.2.2) (fun _ => awake x.2))

theorem select_checked : Checked Bit select := by certify_cost [awake_checked]

attribute [local irreducible] awake

theorem select_spec (g : Good E B) (m : B.U u) (b : raw u ≠ 0)
    (a : Stall.Last C (raw u)) (r : d ≤ 2*level u)
    (l : Legal E B p C d x V) (h : Line.Header E.pitch E.limit H) (M : IDs) :
    ∃ V' H' N c, select (p,ask E u V H M) = ((Transit.book V' H',N),c+2) ∧
      Done E B p C d x (raw u) V V' H H' M N c := by
  by_cases t : point u = p
  · obtain ⟨V',H',N,i,e,k⟩ := awake_spec g m b t a r l h M
    refine ⟨V',H',N,i,?_,k⟩
    cases p <;> simp [select,ask,setup,t,branch,ret] at e ⊢ <;> rw [e] <;> simp
  refine ⟨V,H,M,0,?_,skip_spec g m b t l h M⟩
  cases p <;> cases v : point u <;> simp [select,ask,setup,v,branch,ret] at t ⊢

end GMP.Search.Frost

