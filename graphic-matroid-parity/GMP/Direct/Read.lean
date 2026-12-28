import GMP.Direct.Finder
import GMP.Console.Probe

/-! # Primed adjacent entries and virtual entries use the same reader -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}

open GMP.Near.Fixed
variable {e f : h.Badge} {u₁ u₂ : Plugs.Units} {q : Delta.Room W} {row : Row n m}

def Entries (B : h.Bag) (entry : Console.Entry V) (z : V) (c : ℕ) :=
  ∀ {e f : h.Badge} {u₁ u₂ : Plugs.Units},
    Thick.Allowed B false e u₁ → Thick.Allowed B true f u₂ →
    h.rank e.row = h.rank f.row+1 →
    Reads entry z ((e.row.val,u₁),(f.row.val,u₂))
      (B.table (h.upperPort e) (h.lowerPort f)) c

variable {entry : Console.Entry V}

theorem Entries.virtual (ok : Entries B entry z c)
    (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (l : B.sense true r) (s : B.sense true y) (level : h.rank r = h.rank y + 1) :
    Reads entry z (Console.face ((h.pack.1.1,U),false,r.val),Console.face ((h.pack.1.1,U),true,y.val))
      ((B.view true).virtual.A r y) c := by
  rw [B.corner l s level]
  exact ok (B.allowed_virtual lib stored l false (by omega))
    (B.allowed_virtual lib stored s true (by simp)) level

theorem contact (lib : Trail.Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (P : Tour.Points) (w : W) (funds : Commit.Funds V)
    (pay : c+Console.extra ≤ funds.price)
    (ready : ∀ z, funds.valid z → Entries B entry z c) :
    (B.view true).ReadsAt (Console.consult W entry) funds (h.stems L a.rows P w) U := by
  intro i _ j k l left r right f loaded hit cache page v valid
  have le := B.allowed_slot (b:=false) lib stored page loaded l (by omega)
  have ri := B.allowed_slot (b:=true) lib stored page hit r (by simp)
  have eq : h.rank (h.namesAt.atFlag j).row = h.rank (h.namesAt.atFlag k).row + 1 := by
    rw [Scene.address_row,Scene.address_row]
    exact left.trans (congrArg (· + 1) right.symm)
  have test := ready v valid le ri eq
  simp only [Scene.address_row] at test
  have read := Console.consult_spec (a:=(U,h.stems L a.rows P w,cache))
    (cell:=(i,Commit.address j,Commit.address k)) rfl test
  simp only [read.1]
  refine ⟨True.intro,⟨valid,?_⟩,rfl⟩
  exact (Nat.add_le_add_right (read.2.trans pay) _).trans_eq (Nat.add_comm _ _)

end GMP.Direct
