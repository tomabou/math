import GMP.Time.Search.FacingWake

/-!
# A paid combined Grow step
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

theorem score (lib : Library X) (n : ℕ) : 1000*n ≤ Tide.note lib*n := by
  have h : ∀ t : ℕ, 1000 ≤ 1000*(t+500) := by intro; omega
  exact Nat.mul_le_mul_right _ (h (Harbor.bond lib))

theorem charged {a b c e f h i j m n p : ℕ}
    (r₀ : i+b+p ≤ 138001+a) (z₁ : j+c+e+1000*n ≤ 1002000+f+h+1000*m)
    (z₂ : 1000*m ≤ p) :
    1+(i+(j+2+0+1)+1)+1+(c+b+e)+1000*n ≤ 1140100+(f+a+h) := by
  omega

end GMP.Search.Facing

/-!
# Execution of the joint low step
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

attribute [local irreducible] Tide.grow Frost.select

theorem wake_eq
    (e : Tide.grow lib ((p,raw u),V.inner.data,#[]) = ((V'.inner.data,M),i))
    (s : Frost.select (p,Frost.ask E u V.outer H M) =
      ((Transit.book V'.outer H',N),j+2)) :
    wake lib ((p,Frost.setup E u),pane V H) = ((pane V' H',N),1+(i+(j+2+0+1)+1)+1) := by
  simp only [Frost.ask,Frost.setup,Transit.book,Line.scene] at s
  simp only [wake,Frost.setup,pane,Bank.data,Cost.bind,Cost.extend,Cost.alloc,
    Array.replicate_zero,Cost.frame,ret,e,s]

end GMP.Search.Facing

/-!
# The local stream pays for itself before the network appends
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

theorem wake_bound
    (r₀ : i+Tide.funds lib E.limit E.width V'.inner + Tide.note lib*M.size ≤
         138001+Tide.funds lib E.limit E.width V.inner + Tide.note lib*(#[] : IDs).size)
    (z : Frost.Done E B p C d x y V.outer V'.outer H H' M N j) :
    1+(i+(j+2+0+1)+1)+1+credit lib E B p V' H'+1000*N.size ≤
      1140100 + credit lib E B p V H := by
  have a := z.fee
  have b := score lib M.size
  rw [Array.size_empty,Nat.mul_zero,Nat.add_zero] at r₀
  exact charged r₀ a b

end GMP.Search.Facing

/-!
# A paid combined Grow step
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

attribute [local irreducible] Tide.grow Frost.select

theorem wake_spec (g : Good E B) (l : OK lib E B p C d x V)
    (h : Line.Header E.pitch E.limit H) (m : B.U u) (b : raw u ≠ 0)
    (a : Stall.Last C (raw u)) (r : d ≤ 2*level u) :
    ∃ V' H' N c, wake lib ((p,Frost.setup E u),pane V H) = ((pane V' H',N),c) ∧
      Wake lib E B p C d x (raw u) V V' H H' N c := by
  have q := District.future g.rank (d:=d) (y:=raw u) (by rw [← (g.typed m).code]; exact r) p C
  obtain ⟨R,M,i,e,t,y,f,r₀⟩ := Tide.grow_spec l.core g.rank b (g.typed m).key a q #[]
  obtain ⟨Y,H',N,j,s,z⟩ := Frost.select_spec g m b a r l.gate h M
  let V' : Bank X := ⟨Y,R⟩
  exact ⟨V',H',N,1+(i+(j+2+0+1)+1)+1,wake_eq (V:=V) (V':=V') e s,
    ⟨z.ok,t⟩,z.head,⟨z.log,y⟩,Entries.same z.more y,finds g f z.hits,
    wake_bound (V:=V) (V':=V') r₀ z⟩

end GMP.Search.Facing

