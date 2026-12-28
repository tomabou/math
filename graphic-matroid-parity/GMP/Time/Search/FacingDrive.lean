import GMP.Time.Search.FacingWake

/-!
# Advancing a complete calendar to the next join day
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

def dawn (lib : Library X) (z : (Bool × Pair) × Pane X) : Run (Pane X) :=
  Cost.bind (Cost.frame (Tide.openDay lib) (z.2.1.1,z.1,z.2.1.2,z.2.2)) fun t =>
  ret ((t.1,t.2.1),t.2.2)

theorem dawn_checked (lib : Library X) : Checked Bit (dawn lib) := by
  certify_cost [Tide.openDay_checked lib]

structure Dawn (lib : Library X) (E : Config) (B : Book) (p : Bool)
    (C : Marks) (d x f : ℕ) (V V' : Bank X) (H H' : Hub.Sheet ℕ) (c : ℕ) : Prop where
  ok : OK lib E B p C f 0 V'
  head : Line.Header E.pitch E.limit H'
  prior : Mini.Local.Included V.sent V'.sent
  more : Entries E B B p d x f 0 V V' H H' (fun _ => True)
  paid : c+credit lib E B p V' H' ≤ 116013 + credit lib E B p V H

attribute [local irreducible] Tide.openDay

theorem dawn_spec (g : Good E B) (l : OK lib E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (v : d < f) (a : f < E.limit)
    (z : idle E B p d x V) (r : District.Range E B C d f) :
    ∃ V' H' c, dawn lib ((p,f,E.limit),pane V H) = (pane V' H',c) ∧
      Dawn lib E B p C d x f V V' H H' c := by
  obtain ⟨b,t⟩ := l.gate.advance g v r (fun y h => z _ (.inl h))
  have i : Tide.idle E.pitch d x V.inner.log := fun _ _ e =>
    z _ (.inr ⟨rfl,_,e⟩)
  obtain ⟨Y,H',j,e,q,h',o,y,s,k⟩ := Tide.openDay_spec l.core g.rank h v a i (r.gap g p)
  refine ⟨⟨V.outer,Y⟩,H',j+0+1,?_,⟨b,q⟩,h',?_,⟨y,?_⟩,?_⟩
  · simp only [Tide.together] at e
    simp only [dawn,Cost.bind,Cost.frame,pane,Bank.data,e,ret]
  · exact fun _ _ m => m.imp id (s _ _)
  · rintro τ (h|⟨w,n⟩)
    · exact .inl (.inl (t ▸ h))
    have k := o _ n
    rw [← w] at k
    exact .inr ⟨k,trivial⟩
  simp only [credit,funds]
  omega

end GMP.Search.Facing

/-!
# Serving the complete pair of high queues at the least active key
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

abbrev At (X : Type) := ((Bool × Pair) × Pair) × Pane X

def pulse (lib : Library X) (z : At X) : Run (Pane X × Edges) :=
  let p := z.1.1
  let t := z.1.2
  let a := z.2
  Cost.bind (Cost.frame Line.strike
    (((p.1,t.1,t.2,p.2.2),a.1.2),(p.2,t),a.1.1,a.2)) fun x =>
  Cost.bind (Cost.frame (Tide.pulse lib) (x.2,x.1)) fun y =>
  Cost.bind (Cost.frame (Pouch.combine (0,0)) ((y.1.1,y.2.1),y.1.2,y.2.2)) fun w =>
  ret (((w.1.1.1,w.1.2),w.1.1.2),w.2.2)

theorem pulse_checked (lib : Library X) : Checked Bit (pulse lib) := by
  certify_cost [Line.strike_checked,Tide.pulse_checked lib,
    Pouch.combine_checked (0,0) (.pair .index .index)]

def turn (E : Config) (p : Bool) (d y : ℕ) (V : Bank X) (H : Hub.Sheet ℕ) : At X :=
  (((p,E.pitch,E.limit),d,y),pane V H)

structure Pulse (lib : Library X) (E : Config) (B : Book) (p : Bool)
    (C : Marks) (d x y : ℕ) (V V' : Bank X) (H H' : Hub.Sheet ℕ)
    (q : Edges) (c : ℕ) : Prop where
  ok : OK lib E B p (C.set true y) d y V'
  head : Line.Header E.pitch E.limit H'
  prior : Mini.Local.Included V.sent V'.sent
  made : ∀ ⦃i j⦄, V'.sent i j → V.sent i j ∨ i = y ∧ Relay.day E.pitch i j = d
  more : Entries E B B p d x d y V V' H H' (Line.Later d)
  hits : Post.Letters q (Tide.bundle E.pitch d y V'.sent)
  paid : c+credit lib E B p V' H'+990*q.size ≤ 137300 + credit lib E B p V H

end GMP.Search.Facing

/-!
# Maintaining and exposing all reports in a single turn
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

variable {q' : Edges}

theorem letters {L : Links} (e : Post.Letters q (Tide.bundle b d y J))
    (f : Post.Letters q' (Tide.bundle b d y J')) (g : ∀ i j, L i j ↔ J i j ∨ J' i j) :
    Post.Letters (q'++q) (Tide.bundle b d y L) := by
  intro i j
  rw [Array.mem_append,e,f]
  unfold Tide.bundle
  rw [g,or_and_right]
  exact or_comm

theorem served (v : Transit.Arrivals E B B p V.outer V'.outer d x d y (Line.Later d) H H')
    (s : V'.outer.sent = Relay.Combine V.outer.sent J)
    (e : Line.Marked E.pitch d y J)
    (z : Tide.Change E.pitch d x y V.inner.log V'.inner.log q) :
    Mini.Local.Included V.sent V'.sent ∧
    (∀ ⦃i j⦄, V'.sent i j → V.sent i j ∨ i = y ∧ Relay.day E.pitch i j = d) ∧
    Entries E B B p d x d y V V' H H' (Line.Later d) := by
  refine ⟨?_,?_,v.1,?_⟩
  · rintro i j (h|h)
    · exact .inl (s.symm ▸ (show Relay.Combine V.outer.sent J i j from .inl h))
    exact .inr (z.prior _ _ h)
  · rintro i j (h|h)
    · rw [s] at h
      rcases h with w|w
      · exact .inl (.inl w)
      obtain ⟨rfl,t⟩ := e w
      exact .inr ⟨rfl,t⟩
    exact (z.made h).imp Or.inr id
  rintro τ (h|⟨t,h⟩)
  · exact (v.2 τ h).imp Or.inl id
  exact .inl (.inr ⟨t,z.future h⟩)

theorem OK.high (l : Legal E B p C d y V.outer)
    (t : Tide.OK lib E.pitch E.limit E.width E.slots p d y B.L (C.set true y) V.inner) :
    OK lib E B p (C.set true y) d y V := ⟨⟨l.system,l.sent⟩,t⟩

end GMP.Search.Facing

/-!
# Charging the merge of immediate and delayed letters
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

attribute [local irreducible] Line.strike Tide.pulse Pouch.combine

theorem pulse_spec (g : Good E B) (l : OK lib E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (a : Line.Valid E.pitch E.limit d y)
    (r : x < y) (f : first E B p d x V y) (n : Newer E B C d) :
    ∃ V' H' q c, pulse lib (turn E p d y V H) = ((pane V' H',q),c) ∧
      Pulse lib E B p C d x y V V' H H' q c := by
  obtain ⟨v,u⟩ := l.first f
  obtain ⟨Y,H',P,K,i,s,b,h',t,e₁,e₂,e₃,f₁⟩ := Transit.turn_spec g l.gate h a r v
  obtain ⟨R,Q,j,e,z,o,f₂⟩ :=
    Tide.pulse_spec l.core g.rank r a.1 u (fun c => n.time g _ c a.2.1)
  let V' : Bank X := ⟨Y,R⟩
  obtain ⟨y₁,y₂,y₃⟩ := served (V:=V) (V':=V') t e₁ e₂ o
  let c := i+(j+(4+8*P.size+0+1)+1)+1
  refine ⟨V',H',Q++P,c,?_,OK.high b z,h',y₁,y₂,y₃,
    letters e₃ o.entries (fun _ _ => Iff.rfl),?_⟩
  · simp only [Line.turn,Line.scene,Transit.book] at s
    simp only [pulse,turn,pane,Bank.data,Cost.bind,Cost.frame,ret,s,e,
      Pouch.combine_spec,c,V']
  simp only [credit,funds,V',c,Array.size_append]
  omega

end GMP.Search.Facing

