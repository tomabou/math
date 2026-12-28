import GMP.Time.Search.FacingDrive
import GMP.Time.Search.FacingGrow

/-!
# Sharing the header between the two orientations
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

abbrev State (X : Type) := Bool → Facing.Bank X
def pair (a b : Facing.Bank X) : State X := fun p => if p then b else a

abbrev Data (X : Type) := Facing.Data X × Facing.Data X
abbrev Pane (X : Type) := Data X × Pouch.Bags ℕ

variable {S₀ S₁ : State X}

def pane (S : State X) (H : Hub.Sheet ℕ) : Pane X :=
  (((S false).data,(S true).data),H.data)

structure OK (lib : Library X) (E : Config) (B : Book)
    (C : Marks) (d x : ℕ) (S : State X) (H : Hub.Sheet ℕ) : Prop where
  book : Good E B
  bank : ∀ p, Facing.OK lib E B p C d x (S p)
  head : Line.Header E.pitch E.limit H

noncomputable def credit (lib : Library X) (E : Config) (B : Book)
    (S : State X) (H : Hub.Sheet ℕ) :=
  Facing.funds lib E B false (S false) + Facing.credit lib E B true (S true) H

def need (E : Config) (B : Book) (d x : ℕ) (S : State X) (τ : Relay.Stamp) :=
  ∃ p, Facing.need E B p d x (S p) τ

def sent (S : State X) : Links := fun i j => ∃ p, (S p).sent i j

structure Entries (E : Config) (B B' : Book) (d x f y : ℕ)
    (S₀ S₁ : State X) (H H' : Hub.Sheet ℕ) (K : Relay.Stamp → Prop) : Prop where
  prior : ∀ τ, Line.Recorded H τ → Line.Recorded H' τ
  more : ∀ τ, need E B' f y S₁ τ →
    need E B d x S₀ τ ∨ Line.Recorded H' τ ∧ K τ

theorem OK.join (g : Good E B) (a : Facing.OK lib E B false C d x V)
    (b : Facing.OK lib E B true C d x V') (h : Line.Header E.pitch E.limit H) :
    OK lib E B C d x (pair V V') H :=
  ⟨g,fun p => by cases p; exact a; exact b,h⟩

theorem sent_pair (V V' : Facing.Bank X) (i j : ℕ) :
    sent (pair V V') i j ↔ V.sent i j ∨ V'.sent i j := by
  constructor
  · rintro ⟨p,h⟩
    cases p
    · exact .inl h
    exact .inr h
  rintro (h|h)
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

end GMP.Search.Mirror

/-!
# The complete reservation and event records
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

theorem Entries.merge
    (a : Facing.Entries E B B' false d x f y (S₀ false) V H H₀ K₀)
    (b : Facing.Entries E B B' true d x f y (S₀ true) V' H₀ H' K')
    (r : ∀ τ, Line.Recorded H' τ → K₀ τ ∨ K' τ → K τ) :
    Entries E B B' d x f y S₀ (pair V V') H H' K := by
  refine ⟨fun τ h => b.prior _ (a.prior _ h),?_⟩
  rintro τ ⟨p,h⟩
  cases p
  · rcases a.more τ h with v|⟨v,k⟩
    · exact .inl ⟨false,v⟩
    exact .inr ⟨b.prior _ v,r _ (b.prior _ v) (.inl k)⟩
  rcases b.more τ h with v|⟨v,k⟩
  · exact .inl ⟨true,v⟩
  exact .inr ⟨v,r _ v (.inr k)⟩

theorem Entries.both
    (a : Facing.Entries E B B' false d x f y (S₀ false) V H H₀ K)
    (b : Facing.Entries E B B' true d x f y (S₀ true) V' H₀ H' K) :
    Entries E B B' d x f y S₀ (pair V V') H H' K :=
  Entries.merge a b fun _ _ h => h.elim id id

theorem Entries.stamps (h : Line.Header E.pitch E.limit H')
    (a : Facing.Entries E B B' false d x d x (S₀ false) V H H₀ (Line.At (stamp false u)))
    (b : Facing.Entries E B B' true d x d x (S₀ true) V' H₀ H' (Line.At (stamp true u))) :
    Entries E B B' d x d x S₀ (pair V V') H H' (Line.At (raw u)) := by
  apply Entries.merge a b
  intro τ t s
  have f : (ofLex τ).2 ≠ 0 := (h.static t).2.1
  rcases s with s|s <;> exact s.trans (stamp_pos (s ▸ f)).2.2

theorem sent_same (a : Facing.Tags (S₀ false) V) (b : Facing.Tags (S₀ true) V') :
    sent (pair V V') = sent S₀ := by
  funext i j
  apply propext
  rw [sent_pair,a.eq,b.eq]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  rintro ⟨p,e⟩
  cases p
  · exact .inl e
  exact .inr e

end GMP.Search.Mirror

/-!
# Bootstrapping all copies, the common header and the edge clocks
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

abbrev Shape := Pair × Pair × (ℕ × ℕ × ℕ)
def shape (E : Config) : Shape :=
  ((E.radius,E.a.lifts),(E.pitch,E.limit),E.width,E.depth,E.bound)

abbrev Input := Shape × (Mini.Kit × Mini.Kit) × Batch

def supply (s : Shape) (p : Bool) (t : Mini.Kit) (P : Batch) (h : Pouch.Bags ℕ) :
    Facing.Setup :=
  ((t,s.2.1.2,s.2.2.1),(((s.1.1,s.1.2,p),s.2.1),P),h)

def start (_lib : Library X) (z : Input) : Run (Pane X) :=
  Cost.bind (Pouch.empty 0 z.1.2.1.2) fun h =>
  Cost.bind (Cost.frame (Facing.start (X:=X))
    ((z.1,z.2.1.2),supply z.1 false z.2.1.1 z.2.2 h)) fun a =>
  Cost.bind (Cost.frame (Facing.start (X:=X))
    (a.2.2.1,supply a.1.1 true a.1.2 a.2.1 a.2.2.2)) fun t =>
  ret ((t.1,t.2.2.1),t.2.2.2)

theorem start_checked (lib : Library X) : Checked Bit (start lib) := by
  unfold start supply
  certify_cost [Pouch.empty_checked 0 .index,Facing.start_checked lib]

structure Boot (lib : Library X) (E : Config) (B : Book)
    (S : State X) (H : Hub.Sheet ℕ) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B Muster.empty 0 0 S H
  quiet : ∀ τ, ¬need E B 0 0 S τ
  empty : ∀ i j, ¬sent S i j
  paid : c+credit lib E B S H ≤ 210+2*Transit.levy E P

theorem empty_header (m : ℕ) : Tide.onHold m (Hub.initial 0 m) = 0 := by
  simp [Tide.onHold,Line.count,Hub.initial,Pouch.mass]

end GMP.Search.Mirror

/-!
# The vacant calendar and its initial funding
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

attribute [local irreducible] Facing.start

theorem start_eq
    (s : Facing.start (Facing.setup E false (Hub.initial 0 E.limit) kit P) =
      ((P,Facing.pane V H₀),i))
    (t : Facing.start (Facing.setup E true H₀ kit' P) =
      ((P,Facing.pane V' H),j)) (lib : Library X) :
    start lib (shape E,(kit,kit'),P) = (pane (pair V V') H,15+(i+(j+0+1)+1)+1) := by
  simp only [Facing.setup,Facing.pane,Transit.start,Config.dim,Hub.initial] at s t
  simp only [start,shape,supply,pane,pair,Cost.bind,Cost.frame,ret,(Pouch.empty_spec 0 E.limit).2,
    s,t,ite_true,ite_false,Bool.false_eq_true]

theorem start_spec (lib : Library X) (g : Good E B)
    (m : B.U = fun _ => False) (a : B.clock = 1) (l : B.L = [])
    (w : Bundle P.toList (City.Arcs E.a B.Z)) (k : Mini.Kit.Valid E.slots kit)
    (k' : Mini.Kit.Valid E.slots kit') (t : 0 < E.slots) :
    ∃ S H c, start lib (shape E,(kit,kit'),P) = (pane S H,c) ∧ Boot lib E B S H P c := by
  obtain ⟨V,H₀,i,s,x⟩ := Facing.start_spec lib g (Line.header ..) m a l w false k t
  obtain ⟨V',H,j,r,y⟩ := Facing.start_spec lib g x.head m a l w true k' t
  refine ⟨pair V V',H,_,start_eq s r lib,OK.join g x.ok y.ok y.head,?_,?_,?_⟩
  · rintro τ ⟨p,h⟩
    cases p
    · exact x.quiet _ h
    exact y.quiet _ h
  · rintro i j ⟨p,h⟩
    cases p
    · exact x.empty _ _ h
    exact y.empty _ _ h
  have h₁ := x.paid
  have h₂ := y.paid
  rw [empty_header] at h₁
  simp only [credit,Facing.credit,pair,ite_true,ite_false,Bool.false_eq_true] at h₁ h₂ ⊢
  omega

end GMP.Search.Mirror

/-!
# Sequential distribution of both physical arrival logs
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

abbrev EntryInfo := Shape × Bool × Frost.Name
abbrev Load (X : Type) := EntryInfo × (Tickets × Batch) × Pane X

def name (u : Signal) : Frost.Name := (point u,u.id,raw u)

def fill (E : Config) (hot : Bool) (S : State X) (H : Hub.Sheet ℕ)
    (u : Signal) (A : Tickets) (P : Batch) : Load X :=
  ((shape E,hot,name u),(A,P),pane S H)

def letter (a : EntryInfo) (p : Bool) (b : Tickets × Batch) (v : Facing.Pane X) :
    Facing.Load X :=
  let s := a.1
  (((a.2.1,a.2.2.2.2),b.1,s.2.2.1,s.2.2.2.1,p),
    (((s.1.1,s.1.2,p),s.2.1),a.2.2,b.2),v)

def upload (lib : Library X) (z : Load X) : Run (Pane X) :=
  let g := z.2.2
  Cost.bind (Cost.frame (Facing.upload lib)
    ((z.1,g.1.2),letter z.1 false z.2.1 (g.1.1,g.2))) fun r =>
  Cost.bind (Cost.frame (Facing.upload lib)
    (r.2.2.1,letter r.1.1 true r.2.1 (r.1.2,r.2.2.2))) fun s =>
  ret ((s.1,s.2.2.1),s.2.2.2)

theorem upload_checked (lib : Library X) : Checked Bit (upload lib) := by
  unfold upload letter
  certify_cost [Facing.upload_checked lib]

attribute [local irreducible] Facing.upload

theorem upload_eq
    (s : Facing.upload lib (Facing.fill E false hot (S₀ false) H u A P) =
      (((A,P),Facing.pane V H₀),i))
    (t : Facing.upload lib (Facing.fill E true hot (S₀ true) H₀ u A P) =
      (((A,P),Facing.pane V' H'),j)) :
    upload lib (fill E hot S₀ H u A P) = (pane (pair V V') H',i+(j+0+1)+1) := by
  simp only [Facing.fill,Facing.pane,Config.dim] at s t
  simp only [upload,fill,name,shape,letter,pane,pair,Cost.bind,Cost.frame,ret,s,t,
    ite_true,ite_false,Bool.false_eq_true]

def rate (lib : Library X) (E : Config) (A : Tickets) (P : Batch) :=
  2+2*Facing.rate lib E A P

structure Insertion (lib : Library X) (E : Config) (B B' : Book)
    (C : Marks) (d x : ℕ) (S₀ S₁ : State X) (H H' : Hub.Sheet ℕ)
    (u : Signal) (A : Tickets) (P : Batch) (c : ℕ) : Prop where
  ok : OK lib E B' C d x S₁ H'
  log : sent S₁ = sent S₀
  more : Entries E B B' d x d x S₀ S₁ H H' (Line.At (raw u))
  paid : c+credit lib E B' S₁ H' ≤ rate lib E A P + credit lib E B S₀ H

end GMP.Search.Mirror

/-!
# A single fee for both orientations of every uploaded record
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

theorem upload_spec (l : OK lib E B C d x S₀ H) (m : Fresh E B u)
    (e : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B (Chill.set C hot (raw u)) d x u) :
    ∃ S₁ H' c, upload lib (fill E hot S₀ H u A P) = (pane S₁ H',c) ∧
      Insertion lib E B (B.push Z u A) (Chill.set C hot (raw u)) d x S₀ S₁ H H' u A P c := by
  obtain ⟨V,H₀,i,s,z⟩ := Facing.upload_spec l.book (l.bank false) l.head m e w
  obtain ⟨V',H',j,t,z'⟩ := Facing.upload_spec l.book (l.bank true) z.head m e w
  refine ⟨pair V V',H',_,upload_eq s t,OK.join (l.book.push m e) z.ok z'.ok z'.head,
    sent_same z.log z'.log,Entries.stamps z'.head z.more z'.more,?_⟩
  have h₁ := z.paid
  have h₂ := z'.paid
  simp only [credit,Facing.credit,pair,ite_true,ite_false,Bool.false_eq_true,rate] at h₁ h₂ ⊢
  omega

theorem earlier (s : Mini.Local.Included (S₀ false).sent V.sent)
    (t : Mini.Local.Included (S₀ true).sent V'.sent) :
    Mini.Local.Included (sent S₀) (sent (pair V V')) := by
  rintro i j ⟨p,h⟩
  cases p
  · exact ⟨false,s _ _ h⟩
  exact ⟨true,t _ _ h⟩

def idle (E : Config) (B : Book) (d x : ℕ) (S : State X) :=
  ∀ y, ¬need E B d x S (Relay.atTime d y)

def first (E : Config) (B : Book) (d x : ℕ) (S : State X) (y : ℕ) :=
  ∀ z, need E B d x S (Relay.atTime d z) → y ≤ z

theorem OK.clock (w : OK lib E B C d x S₀ H) (s : need E B d x S₀ τ) :
    Relay.atTime d x < τ := s.elim fun p t => (w.bank p).clock t

theorem OK.valid (w : OK lib E B C d x S₀ H)
    (s : need E B d x S₀ (Relay.atTime f y)) :
    Line.Valid E.pitch E.limit f y := s.elim fun p t => (w.bank p).valid t

end GMP.Search.Mirror

/-!
# Two prepasses before the shared day header is opened
-/

namespace GMP.Search.Mirror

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
  {V V' R₀ R₁ : Facing.Bank X} {kit' : Mini.Kit}

variable {S₀ S₁ : State X}

def dawn (lib : Library X) (z : Pair × Pane X) : Run (Pane X) :=
  let g := z.2
  Cost.bind (Cost.frame (Facing.dawn lib)
    ((z.1,g.1.2),(false,z.1),g.1.1,g.2)) fun r =>
  Cost.bind (Cost.frame (Facing.dawn lib)
    (r.2.1,(true,r.1.1),r.1.2,r.2.2)) fun s =>
  ret ((s.1,s.2.1),s.2.2)

theorem dawn_checked (lib : Library X) : Checked Bit (dawn lib) := by
  certify_cost [Facing.dawn_checked lib]

structure Dawn (lib : Library X) (E : Config) (B : Book)
    (C : Marks) (d x f : ℕ) (S₀ S₁ : State X)
    (H H' : Hub.Sheet ℕ) (c : ℕ) : Prop where
  ok : OK lib E B C f 0 S₁ H'
  prior : Mini.Local.Included (sent S₀) (sent S₁)
  more : Entries E B B d x f 0 S₀ S₁ H H' (fun _ => True)
  paid : c+credit lib E B S₁ H' ≤ 232028+credit lib E B S₀ H

attribute [local irreducible] Facing.dawn

theorem dawn_spec (l : OK lib E B C d x S₀ H) (v : d < f) (a : f < E.limit)
    (z : idle E B d x S₀) (r : District.Range E B C d f) :
    ∃ S₁ H' c, dawn lib ((f,E.limit),pane S₀ H) = (pane S₁ H',c) ∧
      Dawn lib E B C d x f S₀ S₁ H H' c := by
  have z₀ (p : Bool) : Facing.idle E B p d x (S₀ p) := fun _ e => z _ ⟨p,e⟩
  obtain ⟨V,H₀,i,s,k⟩ := Facing.dawn_spec l.book (l.bank false) l.head v a (z₀ _) r
  obtain ⟨V',H',j,t,k'⟩ := Facing.dawn_spec l.book (l.bank true) k.head v a (z₀ _) r
  refine ⟨pair V V',H',i+(j+0+1)+1,?_,OK.join l.book k.ok k'.ok k'.head,
    earlier k.prior k'.prior,Entries.both k.more k'.more,?_⟩
  · simp only [Facing.pane] at s t
    simp only [dawn,pane,pair,Cost.bind,Cost.frame,ret,s,t,ite_true,ite_false,
      Bool.false_eq_true]
  have h₁ := k.paid
  have h₂ := k'.paid
  simp only [credit,Facing.credit,pair,ite_true,ite_false,Bool.false_eq_true] at h₁ h₂ ⊢
  omega

end GMP.Search.Mirror

