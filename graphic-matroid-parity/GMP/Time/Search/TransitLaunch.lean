import GMP.Time.Search.ChillSet

/-!
# Converting an arc log twice without duplicating a mutable array
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

def convert (z : (ℕ × Bool) × Batch) : Run (Batch × Edges) :=
  Cost.bind (Cost.extend z 0 (0,0)) fun k =>
  Cost.bind (Street.gather (k.1.2,k.1.1,k.2)) fun q =>
  ret (q.1,q.2.2)

theorem convert_checked : Checked Bit convert := by certify_cost [gather_checked]

theorem convert_spec (w : Bundle P.toList F) (n : ℕ) (p : Bool) :
    ∃ q i, convert ((n,p),P) = ((P,q),i) ∧ Lists q.toList (image n p F) ∧
      q.size ≤ P.size ∧ i ≤ 7+1742*P.size := by
  refine ⟨_,_,?_,packed_spec w n p⟩
  simp only [convert,pack,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,
    Street.gather,Each.run_eq,ret]

def slot (z : ℕ × Bool × ℕ) :=
  Street.index.rank (z.1,(0,z.2.2,0),z.2.1,(Wire.dark,Wire.null),0)

theorem slot_expr : Expr Bit slot := by
  unfold slot Wire.dark Wire.null
  certify_cost [Street.index.ranked]

theorem slot_spec (E : Config) (u : Signal) :
    (slot (E.radius,point u,u.id)).1 = E.pin u ∧
    (slot (E.radius,point u,u.id)).2 ≤ 800 :=
  ⟨rfl,(Street.index.rank_le _).trans index_cost⟩

def key (z : Bool × Bool × ℕ) :=
  branch (ret z.1)
    (fun _ => branch (ret z.2.1) (fun _ => ret 0) (fun _ => ret z.2.2))
    (fun _ => branch (ret z.2.1) (fun _ => ret z.2.2) (fun _ => ret 0))

theorem key_expr : Expr Bit key := by certify_cost

theorem key_spec (p : Bool) (u : Signal) :
    key (p,point u,raw u) = (stamp p u,2) := by
  cases p <;> cases h : point u <;> simp [key,stamp,h,branch,ret]

end GMP.Search.Transit

/-!
# A paid relay calendar on the shared geometric book
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

structure Log where
  port : Line.Port
  sent : Links

abbrev View := Line.Book
def book (W : Log) (H : Hub.Sheet ℕ) : View := Line.scene W.port H

def Reports (b : ℕ) (τ : Relay.Stamp) (J : Links) :=
  ∀ ⦃i j⦄, J i j → Relay.HighSide b i j ∧ Relay.due b i j ≤ τ

structure Legal (E : Config) (B : Book) (p : Bool) (C : Marks) (d x : ℕ) (V : Log) : Prop where
  system : Line.Good (net E B p) (sources E B p) (sinks E B p C) V.port E.pitch E.limit
    (Relay.atTime d x) V.sent
  sent : Reports E.pitch (Relay.atTime d x) V.sent

def due (E : Config) (B : Book) (p : Bool) (d x : ℕ) (V : Log) :=
  Line.Need (net E B p) V.port E.pitch (Relay.atTime d x)

def cost (n : ℕ) (D : System) (W : Line.Port) := 500000*Line.debt D n W
noncomputable def funds (E : Config) (B : Book) (p : Bool) (V : Log) :=
  cost E.limit (net E B p) V.port

variable {V V' : Log}

theorem Legal.proves (l : Legal E B p C d x V) (g : Good E B) (a : V.sent i j) :
    Edge E B p C i j ∧ Relay.HighSide E.pitch i j ∧
      Relay.due E.pitch i j ≤ Relay.atTime d x :=
  ⟨g.through (l.system.state.reports a),l.sent a⟩

theorem Legal.pending (l : Legal E B p C d x V) (g : Good E B) (a : due E B p d x V τ) :
    ∃ i j, Edge E B p C i j ∧ Relay.HighSide E.pitch i j ∧ Relay.due E.pitch i j = τ := by
  obtain ⟨_,_,t,e⟩ := a
  exact ⟨_,_,g.through (t.1.connects l.system.state.high l.system.state.low),t.1.side,e⟩

theorem Legal.advance (l : Legal E B p C d x V) (g : Good E B) (h : d < f)
    (r : Range E B C d f)
    (n : ∀ y, ¬due E B p d x V (Relay.atTime d y)) :
    Legal E B p C f 0 V ∧ due E B p f 0 V = due E B p d x V := by
  have a : Relay.atTime d x ≤ Relay.atTime f 0 := Relay.atTime_le.mpr (.inl h)
  obtain ⟨z,k⟩ := l.system.advance a (by
    intro s m
    obtain ⟨i,j,t,_,rfl⟩ := l.pending g m
    have z := Relay.atTime_lt.mp (l.system.clock m)
    have o := r t (z.resolve_right (fun e => n i ((congrArg (fun d => Relay.atTime d i) e.1) ▸ m)))
    exact Prod.Lex.toLex_lt_toLex'.mpr ⟨o,fun _ => Nat.pos_of_ne_zero t.pos.1⟩)
  exact ⟨⟨z,fun _ _ h => ⟨(l.sent h).1,(l.sent h).2.trans a⟩⟩,k⟩

end GMP.Search.Transit

/-!
# Cost and historical replay of one physical relay turn
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {V V' : Log}

theorem Reports.new (z : Reports b (Relay.atTime d x) J)
    (e : Line.Marked b d y J') (s : ∀ ⦃i j⦄, J' i j → Relay.HighSide b i j)
    (r : x < y) : Reports b (Relay.atTime d y) (Relay.Combine J J') := by
  rintro i j (l|l)
  · exact ⟨(z l).1,(z l).2.trans (Relay.atTime_le.mpr (.inr ⟨rfl,r.le⟩))⟩
  obtain ⟨rfl,f⟩ := e l
  exact ⟨s l,by rw [Relay.due,f]⟩

theorem Reports.turn (z : Reports b (Relay.atTime d x) J)
    (e : Line.Marked b d y J') (s : Post.Letters q J') (r : x < y) :
    Post.Letters q (Tide.bundle b d y (Relay.Combine J J')) := by
  intro i j
  rw [s]
  constructor
  · intro h
    obtain ⟨rfl,p⟩ := e h
    exact ⟨.inr h,rfl,p⟩
  rintro ⟨h|h,rfl,p⟩
  · have w := (z h).2
    rw [Relay.due,p,Relay.atTime_le] at w
    omega
  exact h

theorem pay (a : Line.Pulse D W W' H H' q n k c) :
    c+cost n D W'+Tide.onHold n H'+1000*q.size ≤
      141+cost n D W+Tide.onHold n H := by
  have := a.price
  have := a.keys
  have := a.size
  have := a.paid
  unfold cost Tide.onHold
  omega

end GMP.Search.Transit

/-!
# Resolving the current high key in one orientation
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {V V' : Log}

def Arrivals (E : Config) (B B' : Book) (p : Bool) (V V' : Log)
    (d x f y : ℕ) (K : Relay.Stamp → Prop) (H H' : Hub.Sheet ℕ) :=
  Line.Changes (net E B p) (net E B' p) V.port V'.port E.pitch
    (Relay.atTime d x) (Relay.atTime f y) K H H'

theorem turn_spec (g : Good E B) (l : Legal E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (k : Line.Valid E.pitch E.limit d y)
    (r : x < y)
    (n : ∀ τ, due E B p d x V τ → Relay.atTime d y ≤ τ) :
    ∃ V' H' q J' fee, Line.strike (Line.turn V.port H E.pitch E.limit d y) =
          ((book V' H',q),fee) ∧
      Legal E B p C d y V' ∧ Line.Header E.pitch E.limit H' ∧
      Arrivals E B B p V V' d x d y (Line.Later d) H H' ∧
      V'.sent = Relay.Combine V.sent J' ∧ Line.Marked E.pitch d y J' ∧
      Post.Letters q (Tide.bundle E.pitch d y V'.sent) ∧
      fee+funds E B p V'+Tide.onHold E.limit H'+1000*q.size ≤
        141+funds E B p V+Tide.onHold E.limit H := by
  have t : Relay.atTime d x < Relay.atTime d y := Relay.atTime_lt.mpr (.inr ⟨rfl,r⟩)
  obtain ⟨Y,H',Q,K,i,c,e,a,b,m,e₁,e₂,e₃⟩ :=
    Line.strike_spec h l.system (g.safe _) k t n
  have s : ∀ ⦃i j⦄, K i j → Relay.HighSide E.pitch i j := by
    intro i j w
    obtain ⟨rfl,e⟩ := e₂ w
    have := k.2.2
    unfold Relay.day at e
    unfold Relay.HighSide
    omega
  exact ⟨⟨Y,Relay.Combine V.sent K⟩,H',Q,K,c,e,⟨a,l.sent.new e₂ s r⟩,
    b,m,rfl,e₂,l.sent.turn e₂ e₁ r,pay e₃⟩

end GMP.Search.Transit

/-!
# Admission of a batch into one orientation
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {V V' : Log}

abbrev Upload := ((Dimensions × Pair) × Pair × Batch) × View

def submit (z : Upload) : Run (Batch × View) :=
  let a := z.1.1
  Cost.bind (Cost.frame convert (((a,z.1.2.1),z.2),(a.1.1,a.1.2.2),z.1.2.2)) fun k =>
  Cost.frame Line.enter (k.2.1,((k.1.1.1,k.1.1.2,k.2.2),k.1.2))

theorem submit_checked : Checked Bit submit := by
  certify_cost [convert_checked,Line.enter_checked]

def supply (E : Config) (p : Bool) (V : Log) (H : Hub.Sheet ℕ)
    (r x : ℕ) (P : Batch) : Upload :=
  (((E.dim p,E.pitch,E.limit),(r,x),P),book V H)

def levy (E : Config) (P : Batch) :=
  1700+62*E.a.lifts+3004000*P.size

attribute [local irreducible] convert Line.enter

theorem submit_spec (w : Bundle P.toList F) (h : Line.Header E.pitch E.limit H)
    (g : Line.Good D S T V.port E.pitch E.limit τ V.sent)
    (e : D.Grows D' c (image E.radius p F)) (s : D.dim = E.dim p)
    (v : y ≠ 0 → Tray.Small E.pitch E.limit y)
    (a : Relay.Insertion D D' S T E.pitch τ r y) :
    ∃ V' H' fee, submit (supply E p V H r y P) = ((P,book V' H'),fee) ∧
      Line.Good D' (Relay.extend S r y) T V'.port E.pitch E.limit τ V'.sent ∧
      Line.Header E.pitch E.limit H' ∧
      Line.Changes D D' V.port V'.port E.pitch τ τ (Line.At y) H H' ∧
      V'.sent = V.sent ∧
      fee+cost E.limit D' V'.port+Tide.onHold E.limit H' ≤
        700+62*E.a.lifts+3004000*P.size+cost E.limit D V.port+Tide.onHold E.limit H := by
  obtain ⟨Q,i,e₁,w₁,t₁,l₁⟩ := convert_spec w E.radius p
  obtain ⟨Y,H',j,e₂,g',h',c',a₁,a₂,a₃,l₂⟩ := Line.enter_spec h g e w₁ v a
  refine ⟨⟨Y,V.sent⟩,H',i+j+1,?_,g',h',c',rfl,?_⟩
  · simp only [Line.enrollment,s] at e₂
    simp only [submit,supply,Cost.bind,Cost.frame,book,Config.dim,e₁]
    simp only [Config.dim] at e₂
    rw [e₂]
  change i+j+1+cost E.limit D' Y+Tide.onHold E.limit H' ≤ _
  rw [System.tiers,s] at l₂
  simp only [Config.dim] at l₂
  unfold cost Tide.onHold Line.debt
  omega

end GMP.Search.Transit

/-!
# Charging each uploaded signal and all its arcs
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {V V' : Log}

abbrev Input := ((Dimensions × Pair) × (Bool × Pair) × Batch) × View

def enroll (z : Input) : Run (Batch × View) :=
  let a := z.1.1
  let v := z.1.2.1
  Cost.bind (slot (a.1.1,v.1,v.2.1)) fun r =>
  Cost.bind (key (a.1.2.2,v.1,v.2.2)) fun x =>
  submit ((a,(r,x),z.1.2.2),z.2)

theorem enroll_checked : Checked Bit enroll := by certify_cost [slot_expr,key_expr,submit_checked]

def form (E : Config) (p : Bool) (V : Log) (H : Hub.Sheet ℕ)
    (u : Signal) (P : Batch) : Input :=
  (((E.dim p,E.pitch,E.limit),(point u,u.id,raw u),P),book V H)

theorem pack (w : Added #[] P F) : Bundle P.toList F := by
  obtain ⟨l,t,f⟩ := w
  simpa only [t,Array.toList_empty,List.nil_append] using f

attribute [local irreducible] submit slot key

theorem enroll_spec (z : Good E B) (l : Legal E B p C d x V)
    (h : Line.Header E.pitch E.limit H)
    (m : Fresh E B u) (e : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B C d x u) :
    ∃ V' H' fee, enroll (form E p V H u P) = ((P,book V' H'),fee) ∧
      Legal E (B.push Z u A) p C d x V' ∧ Line.Header E.pitch E.limit H' ∧
      Arrivals E B (B.push Z u A) p V V' d x d x (Line.At (stamp p u)) H H' ∧
      V'.sent = V.sent ∧
      fee+funds E (B.push Z u A) p V'+Tide.onHold E.limit H' ≤
        levy E P+funds E B p V+Tide.onHold E.limit H := by
  have z' := z.push m e
  obtain ⟨F,c,g⟩ := Street.grows e z.names z'.names (m.when.symm ▸ z.date) z.wide z'.wide p
  have v : stamp p u ≠ 0 → Tray.Small E.pitch E.limit (stamp p u) := by
    intro f
    rw [(stamp_pos f).2.2]
    exact ⟨m.typed.key,by rw [← m.typed.code]; exact m.typed.day⟩
  obtain ⟨Y,H',i,r,a,h',k,r₁,t⟩ :=
    submit_spec (pack c) h l.system g rfl v (z.insertion m e w p g)
  obtain ⟨f₁,f₂⟩ := slot_spec E u
  refine ⟨Y,H',(slot (E.radius,point u,u.id)).2+(2+i+1)+1,?_,⟨?_,r₁.symm ▸ l.sent⟩,h',k,r₁,?_⟩
  · simp only [enroll,form,Cost.bind,Config.dim,f₁,key_spec]
    simp only [supply,Config.dim] at r
    rw [r]
  · rw [source_push,sink_push w.asleep]
    exact a
  change _ + cost E.limit _ Y.port + _ ≤ _
  unfold funds levy
  change i + cost E.limit (net E (B.push Z u A) p) Y.port + _ ≤ _ at t
  omega

end GMP.Search.Transit

/-!
# Installing the initial relays and their arcs
-/

namespace GMP.Search.Transit

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire Street District
open City (State Signal Entry Station)
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

variable {D D' : System} {T S S' T' R : Links} {J J' : Links} {H H' : Hub.Sheet ℕ}
  {τ σ : Relay.Stamp} {F : Wire.Relation} {q : Edges} {W W' : Line.Port}

variable {V V' : Log}

abbrev Start := ((Dimensions × Pair) × Batch) × Pouch.Bags ℕ

def launch (z : Start) : Run (Batch × View) :=
  Cost.bind (Line.openPort (z.1.1.1.1,z.1.1.2.2)) fun y =>
  submit ((z.1.1,(0,0),z.1.2),y,z.2)

def start (E : Config) (p : Bool) (H : Hub.Sheet ℕ) (P : Batch) : Start :=
  (((E.dim p,E.pitch,E.limit),P),H.data)

theorem launch_checked : Checked Bit launch := by certify_cost [Line.open_checked,submit_checked]

theorem dormant (D D' : System) (b : ℕ) (τ : Relay.Stamp) :
    Relay.Insertion D D' Hub.none Hub.none b τ 0 0 := by
  refine ⟨by simp,?_,by simp⟩
  rintro i j k (e|e)
  · exact False.elim e
  exact False.elim (e.1 rfl)

attribute [local irreducible] submit Line.openPort

theorem launch_spec (z : Good E B) (h : Line.Header E.pitch E.limit H)
    (m : B.U = fun _ => False) (a : B.clock = 1)
    (w : Bundle P.toList (City.Arcs E.a B.Z)) (p : Bool) (C : Marks) :
    ∃ V H' fee, launch (start E p H P) = ((P,book V H'),fee) ∧
      Legal E B p C 0 0 V ∧ Line.Header E.pitch E.limit H' ∧ V.sent = Hub.none ∧
      (∀ t, Line.Recorded H t → Line.Recorded H' t) ∧
      (∀ τ, ¬due E B p 0 0 V τ) ∧
      fee+funds E B p V+Tide.onHold E.limit H' ≤ levy E P+Tide.onHold E.limit H := by
  have c : (net E B p).Safe 1 := a ▸ z.safe p
  have s : Hub.none = sources E B p := by
    funext i j
    simp [sources,m,Hub.none]
  have t : Hub.none = sinks E B p C := by
    funext i j
    simp [sinks,m,Hub.none]
  have v : Relay.extend Hub.none 0 0 = sources E B p := by
    funext i j
    simp [Relay.extend,s]
  let U : Log := ⟨Line.vacant E.limit (E.dim p),Hub.none⟩
  obtain ⟨Y,H',k,e,g,h',l,r,y⟩ := submit_spec (V:=U) (p:=p) w h
    (Line.vacant_good E.pitch E.limit (E.dim p) (Relay.atTime 0 0))
    (System.initial c) rfl (by simp) (dormant ..)
  obtain ⟨y₁,y₂⟩ := Line.open_eq E.limit (E.dim p)
  rw [v,t] at g
  let i := (Line.openPort (E.radius,E.limit)).2
  refine ⟨Y,H',i+k+1,?_,⟨g,?_⟩,h',r,l.1,?_,?_⟩
  · simp only [supply,book,U,Line.scene,Config.dim] at e
    simp only [Config.dim] at y₁
    simp only [launch,start,Config.dim,Cost.bind,y₁,e,i,book,Line.scene]
  · rw [r]
    exact fun _ _ m => False.elim m
  · intro τ b
    rcases l.2 τ b with v|v
    · exact Line.vacant_none _ _ _ _ _ v
    have q := g.valid b
    exact q.2.1 v.2
  change k + cost E.limit (net E B p) Y.port + _ ≤
     _ + cost E.limit (System.blank (E.dim p)) (Line.vacant E.limit (E.dim p)) + _ at y
  unfold cost at y
  rw [Line.vacant_price] at y
  change i ≤ 866 at y₂
  unfold funds levy cost
  omega

end GMP.Search.Transit

