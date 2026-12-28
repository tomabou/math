import GMP.Time.Search.MirrorDawn

/-!
# Both endpoint orientations of an original-terminal discovery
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

abbrev Scan (X : Type) := Frost.Settings × Pane X

def wake (lib : Library X) (z : Scan X) : Run (Pane X × IDs) :=
  let g := z.2
  Cost.bind (Cost.frame (Facing.wake lib)
    ((z.1,g.1.2),(false,z.1),g.1.1,g.2)) fun r =>
  Cost.bind (Cost.frame (Facing.wake lib)
    ((r.2.1.1,r.2.2),(true,r.1.1),r.1.2,r.2.1.2)) fun s =>
  Cost.bind (Cost.frame (Pouch.combine 0)
    (((s.1.1,s.2.1.1),s.2.1.2),s.1.2,s.2.2)) fun w =>
  ret (w.1,w.2.2)

theorem wake_checked (lib : Library X) : Checked Bit (wake lib) := by
  certify_cost [Facing.wake_checked lib,Pouch.combine_checked 0 .index]

def hit (E : Config) (B : Book) (y i : ℕ) := ∃ p, District.Target E B p y i

structure Finds (E : Config) (B : Book) (C : Marks) (y : ℕ) (M : IDs) : Prop where
  sound : ∀ i ∈ M, hit E B y i
  earliest : ∀ i, hit E B y i → (∀ j < y, C.L j → ¬hit E B j i) → i ∈ M

theorem finds (s : Facing.Finds E B false C y M) (t : Facing.Finds E B true C y N) :
    Finds E B C y (N++M) := by
  constructor
  · intro i h
    rcases Array.mem_append.mp h with e|e
    · exact ⟨true,t.sound _ e⟩
    exact ⟨false,s.sound _ e⟩
  rintro i ⟨p,f⟩ h
  apply Array.mem_append.mpr
  cases p
  · exact .inr (s.earliest _ f fun j a b k => h j a b ⟨false,k⟩)
  exact .inl (t.earliest _ f fun j a b k => h j a b ⟨true,k⟩)

structure Wake (lib : Library X) (E : Config) (B : Book)
    (C : Marks) (d x y : ℕ) (S₀ S₁ : State X) (H H' : Hub.Sheet ℕ)
    (N : IDs) (c : ℕ) : Prop where
  ok : OK lib E B (C.set false y) d x S₁ H'
  log : sent S₁ = sent S₀
  more : Entries E B B d x d x S₀ S₁ H H' (Line.Later d)
  hits : Finds E B C y N
  paid : c+credit lib E B S₁ H'+990*N.size ≤ 2280207+credit lib E B S₀ H

end GMP.Search.Mirror

/-!
# Charging a pair of low activations and their merge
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

attribute [local irreducible] Facing.wake Pouch.combine

theorem wake_eq
    (s : Facing.wake lib ((false,Frost.setup E u),Facing.pane (S₀ false) H) =
      ((Facing.pane V H₀,M),i))
    (t : Facing.wake lib ((true,Frost.setup E u),Facing.pane (S₀ true) H₀) =
      ((Facing.pane V' H',N),j)) :
    wake lib (Frost.setup E u,pane S₀ H) =
      ((pane (pair V V') H',N++M),i+(j+(4+8*M.size+0+1)+1)+1) := by
  simp only [Facing.pane] at s t
  simp only [wake,pane,pair,Cost.bind,Cost.frame,ret,s,t,Pouch.combine_spec,ite_true,
    ite_false,Bool.false_eq_true]

theorem wake_spec (l : OK lib E B C d x S₀ H) (m : B.U u) (b : raw u ≠ 0)
    (a : Stall.Last C (raw u)) (r : d ≤ 2*level u) :
    ∃ S₁ H' N c, wake lib (Frost.setup E u,pane S₀ H) = ((pane S₁ H',N),c) ∧
      Wake lib E B C d x (raw u) S₀ S₁ H H' N c := by
  obtain ⟨V,H₀,M,i,s,z⟩ := Facing.wake_spec l.book (l.bank false) l.head m b a r
  obtain ⟨V',H',N,j,t,z'⟩ := Facing.wake_spec l.book (l.bank true) z.head m b a r
  refine ⟨pair V V',H',N++M,_,wake_eq s t,OK.join l.book z.ok z'.ok z'.head,
    sent_same z.log z'.log,Entries.both z.more z'.more,finds z.hits z'.hits,?_⟩
  have h₁ := z.paid
  have h₂ := z'.paid
  simp only [credit,Facing.credit,pair,ite_true,ite_false,Bool.false_eq_true,
    Array.size_append] at h₁ h₂ ⊢
  omega

end GMP.Search.Mirror

/-!
# The shared turn, in lexicographic order across the two orientations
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

abbrev At (X : Type) := (Pair × Pair) × Pane X

def turn (E : Config) (d y : ℕ) (S : State X) (H : Hub.Sheet ℕ) : At X :=
  (((E.pitch,E.limit),d,y),pane S H)

def pulse (lib : Library X) (z : At X) : Run (Pane X × Edges) :=
  let g := z.2
  Cost.bind (Cost.frame (Facing.pulse lib)
    ((z.1,g.1.2),((false,z.1.1),z.1.2),g.1.1,g.2)) fun r =>
  Cost.bind (Cost.frame (Facing.pulse lib)
    ((r.2.1.1,r.2.2),((true,r.1.1.1),r.1.1.2),r.1.2,r.2.1.2)) fun s =>
  Cost.bind (Cost.frame (Pouch.combine (0,0))
    (((s.1.1,s.2.1.1),s.2.1.2),s.1.2,s.2.2)) fun w =>
  ret (w.1,w.2.2)

theorem pulse_checked (lib : Library X) : Checked Bit (pulse lib) := by
  certify_cost [Facing.pulse_checked lib,Pouch.combine_checked (0,0) (.pair .index .index)]

structure Pulse (lib : Library X) (E : Config) (B : Book)
    (C : Marks) (d x y : ℕ) (S₀ S₁ : State X) (H H' : Hub.Sheet ℕ)
    (q : Edges) (c : ℕ) : Prop where
  ok : OK lib E B (C.set true y) d y S₁ H'
  prior : Mini.Local.Included (sent S₀) (sent S₁)
  made : ∀ ⦃i j⦄, sent S₁ i j → sent S₀ i j ∨ i = y ∧ Relay.day E.pitch i j = d
  more : Entries E B B d x d y S₀ S₁ H H' (Line.Later d)
  hits : Post.Letters q (Tide.bundle E.pitch d y (sent S₁))
  paid : c+credit lib E B S₁ H'+980*q.size ≤ 274607 + credit lib E B S₀ H

attribute [local irreducible] Facing.pulse Pouch.combine

theorem pulse_eq {q' : Edges}
    (s : Facing.pulse lib (Facing.turn E false d y (S₀ false) H) =
      ((Facing.pane V H₀,q),i))
    (t : Facing.pulse lib (Facing.turn E true d y (S₀ true) H₀) =
      ((Facing.pane V' H',q'),j)) :
    pulse lib (turn E d y S₀ H) =
      ((pane (pair V V') H',q'++q),i+(j+(4+8*q.size+0+1)+1)+1) := by
  simp only [Facing.turn,Facing.pane] at s t
  simp only [pulse,turn,pane,pair,Cost.bind,Cost.frame,ret,s,t,Pouch.combine_spec,ite_true,
    ite_false,Bool.false_eq_true]

end GMP.Search.Mirror

/-!
# The aggregate event and discovery interface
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

theorem pulse_spec (l : OK lib E B C d x S₀ H) (a : Line.Valid E.pitch E.limit d y)
    (r : x < y) (f : first E B d x S₀ y) (n : Newer E B C d) :
    ∃ S₁ H' q c, pulse lib (turn E d y S₀ H) = ((pane S₁ H',q),c) ∧
      Pulse lib E B C d x y S₀ S₁ H H' q c := by
  have f₀ (p : Bool) : Facing.first E B p d x (S₀ p) y := fun _ e => f _ ⟨p,e⟩
  obtain ⟨V,H₀,Q,i,s,z⟩ := Facing.pulse_spec l.book (l.bank false) l.head a r (f₀ _) n
  obtain ⟨V',H',Q',j,t,z'⟩ := Facing.pulse_spec l.book (l.bank true) z.head a r (f₀ _) n
  refine ⟨pair V V',H',Q'++Q,_,pulse_eq s t,OK.join l.book z.ok z'.ok z'.head,
    earlier z.prior z'.prior,?_,Entries.both z.more z'.more,
    Facing.letters z.hits z'.hits (sent_pair _ _),?_⟩
  · intro i j h
    rcases (sent_pair _ _ _ _).mp h with e|e
    · exact (z.made e).imp (fun r => ⟨false,r⟩) id
    exact (z'.made e).imp (fun r => ⟨true,r⟩) id
  have h₁ := z.paid
  have h₂ := z'.paid
  simp only [credit,Facing.credit,pair,ite_true,ite_false,Bool.false_eq_true,
    Array.size_append] at h₁ h₂ ⊢
  omega

def crossing (E : Config) (B : Book) (C : Marks) (x y : ℕ) :=
  ∃ p, Edge E B p C x y

theorem OK.proves (w : OK lib E B C d x S₀ H) (s : sent S₀ i j) :
    crossing E B C i j ∧ Relay.HighSide E.pitch i j ∧ Relay.day E.pitch i j ≤ d := by
  obtain ⟨p,h⟩ := s
  obtain ⟨k,l⟩ := (w.bank p).proves w.book h
  exact ⟨⟨_,k⟩,l⟩

end GMP.Search.Mirror

/-!
# Order reflection from scalar keys back to physical contacts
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

theorem get_lt (w : 0 < b) (s : x ≠ 0) (r : y ≠ 0) :
    Relay.get b x < Relay.get b y ↔ x < y := by
  rw [← not_le,← not_le (a:=y),Relay.get_le w r s]

theorem ordered (e : Relay.HighSide b x y) :
    priority (Relay.get b x) (Relay.get b y) =
      toLex (toLex (Relay.day b x y,Relay.get b x), Relay.get b y) :=
  priority_of_le (le_of_lt (Position.lt_iff.mpr (.inl e)))

theorem lower (w : 0 < b) (a : Relay.HighSide b x y) (h : Relay.HighSide b i j)
    (m : x ≠ 0) (r : y ≠ 0) (s : i ≠ 0) (t : j ≠ 0) :
    priority (Relay.get b x) (Relay.get b y) <
        priority (Relay.get b i) (Relay.get b j) ↔
    Stall.AtOrder b x y < Stall.AtOrder b i j := by
  have k : Relay.get b x = Relay.get b i ↔ x = i := by
    constructor
    · intro e
      exact le_antisymm ((Relay.get_le w m s).mp e.le) ((Relay.get_le w s m).mp e.ge)
    rintro rfl
    rfl
  rw [ordered a,ordered h]
  simp only [Stall.AtOrder,Prod.Lex.toLex_lt_toLex,toLex_inj,Prod.mk.injEq,k,
    get_lt w m s,get_lt w r t]
  tauto

theorem same (e : Stall.AtOrder b x y = Stall.AtOrder b i j) : x = i ∧ y = j := by
  exact Prod.mk.inj (congrArg (fun q => ofLex (ofLex q).2) e)

theorem crossing.pos (e : crossing E B C i j) : i ≠ 0 ∧ j ≠ 0 ∧ C.L j :=
  e.elim fun _ h => h.pos

theorem OK.calendar (g : OK lib E B C d x S₀ H)
    (z : Stall.Join E.width p C B.L i j) (r : Relay.day E.pitch i j ≤ d) :
    Stall.Collected E.pitch (S₀ p).inner.log i j :=
  (g.bank p).core.good.known.collect g.book.rank (g.bank p).core.good.board.calm z r

end GMP.Search.Mirror

/-!
# A first physical contact has actually been sent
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

variable {α : Type*} {G : Contacts α}

def physical (E : Config) (B : Book) (C : Marks) (G : Contacts α) :=
  ∀ ⦃i j⦄, crossing E B C i j → G.edge (Relay.get E.pitch i) (Relay.get E.pitch j)

theorem OK.collected (g : OK lib E B C d x S₀ H) (a : physical E B C G)
    (first : G.First (Relay.get E.pitch i) (Relay.get E.pitch j))
    (e : Stall.Join E.width p C B.L i j) (r : Relay.day E.pitch i j ≤ d) :
    sent S₀ i j := by
  obtain ⟨f,k⟩ := g.book.join e
  let R : Links := fun u v => G.block (Relay.get E.pitch u) = G.block (Relay.get E.pitch v)
  have h : Equivalence R := ⟨fun _ => rfl,fun t => Eq.symm t,fun s t => Eq.trans s t⟩
  by_contra b
  apply first.separate
  apply g.calendar e r R h
  rintro u v ⟨m,n⟩
  have t : sent S₀ u v := ⟨p,.inr m⟩
  obtain ⟨s,l,_⟩ := g.proves t
  rcases n.eq_or_lt with n|n
  · obtain ⟨rfl,rfl⟩ := same n
    exact (b t).elim
  exact first.earlier (a s) ((lower g.book.pitch l k s.pos.1 s.pos.2.1 f.pos.1 f.pos.2.1).mpr n)

theorem OK.firstSent (g : OK lib E B C d x S₀ H) (a : physical E B C G)
    (first : G.First (Relay.get E.pitch i) (Relay.get E.pitch j))
    (e : crossing E B C i j) (k : C.H i) (l : Relay.HighSide E.pitch i j)
    (r : Relay.due E.pitch i j ≤ Relay.atTime d x) :
    sent S₀ i j := by
  obtain ⟨p,e⟩ := e
  rcases g.book.split e k l with h|h
  · exact ⟨p,.inl ((g.bank p).gate.system.state.first (g.book.ends _ _) g.book.pitch
      (fun _ _ y => a ⟨p,g.book.through y⟩) first h l r)⟩
  exact g.collected a first h ((Relay.atTime_le.mp r).elim Nat.le_of_lt (fun f => f.1.le))

theorem OK.sound (g : OK lib E B C d x S₀ H) (a : physical E B C G)
    (e : sent S₀ i j) :
    G.edge (Relay.get E.pitch i) (Relay.get E.pitch j) :=
  a (g.proves e).1

end GMP.Search.Mirror

