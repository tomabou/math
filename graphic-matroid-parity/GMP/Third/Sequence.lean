import GMP.Third.Station

/-! # Physical rows of the issued sequence

All requests with the same update positions produce the same
records. Changing the temporary active bit array leaves the
descriptor seen by the printer unchanged.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI
open GMP.Trail GMP.Shell.Meta GMP.Cost GMP.Queries GMP.Plugs Commit
open GMP.Tour.History (Data)
open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Channels
open scoped Classical Matrix

variable {n m k c i j d lane limit cap amount fee : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W : Type} {F : Thick.Device W Data} {ask : Shelf.Get W}
  {B A : h.Bag} {T : h.Itinerary} {ℓ ℓ' : Tracks.Ledger G}
  {Z : Positions (Row n m)} {front : Front (Row n m)}
  {r w r₃ : Row n m} {e f : h.Badge}
  {sel : ℕ} {ban : Classes.Ban} {slot : Tracks.Badge}
  {tab : Classes.Table Tracks.Badge} {array : Posts.ArrayOf Tracks.Badge}
  {b : Bool} {N : ℕ} {β : Fin 2} {v : Plugs.Units}
  {L : Library} {S : Plugs.Store} {P : Tour.Points} {w₀ : W} {data : Data}
  {roll : Press.Roll W} {ids : Array ℕ} {bits : Array Bool}

attribute [local irreducible] pack

namespace Printer

variable {ε : Bool} {E₀ : h.Printer} {O : Press.Kit W}
  (Y : (B.view ε).Day Z) (paired : Corridor.Paired (k+1) Z)
  (maker : E₀.Installed O ask fee) (current : E₀.online O ε ask c B T roll)

attribute [local irreducible] Press.send

theorem same_descriptor (h : FrozenChart G s t k a) (Z : Positions (Row n m))
    (i : ℕ) (bits : Array Bool) :
    descriptor (h.book bits) Z i = descriptor (h.book #[]) Z i := rfl

def wordAt (h : FrozenChart G s t k a) (ask : Shelf.Get W)
    (Z : Positions (Row n m)) (roll : Press.Roll W) : ℕ → Press.Roll W
  | 0 => roll
  | i+1 => ((Press.send ask).run (wordAt h ask Z roll i,descriptor (h.book #[]) Z i)).1.1

def resultAt (h : FrozenChart G s t k a) (ask : Shelf.Get W)
    (Z : Positions (Row n m)) (roll : Press.Roll W) (i : ℕ) :=
  (Press.send ask).run (wordAt h ask Z roll i,descriptor (h.book #[]) Z i)

include Y paired maker current

theorem working (le : i ≤ k) :
    E₀.writing O ε ask c B (T.arrive B.days Z (B.next Y)) Z i (wordAt h ask Z roll i) := by
  induction i with
  | zero => exact current.start Y
  | succ i ih =>
    have act := maker.action Y paired (show i < k+1 by omega)
      (by simp [Itinerary.arrive]) (ih (by omega)) #[]
    rw [ite_eq_left (show i+1 < k+1 by omega)] at act
    exact act.2.1

theorem early (lt : i < k) :
    (resultAt h ask Z roll i).1.2.1 = false ∧ (resultAt h ask Z roll i).2 ≤ fee+100 := by
  have act := maker.action Y paired (show i < k+1 by omega)
    (by simp [Itinerary.arrive]) (working Y paired maker current lt.le) #[]
  rw [ite_eq_left (show i+1 < k+1 by omega)] at act
  exact ⟨act.1,act.2.2⟩

theorem last :
    let x := resultAt h ask Z roll k
    x.1.2.1 = true ∧ E₀.online O ε ask c (B.next Y) (T.arrive B.days Z (B.next Y)) x.1.1 ∧
      Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt x.1.2.2 ∧
      x.1.2.2.size ≤ 4*multiple B ε*(2*k+1) ∧ x.2 ≤ fee+changes B ε c := by
  have act := maker.action Y paired (Nat.lt_succ_self k)
    (by simp [Itinerary.arrive]) (working Y paired maker current le_rfl) #[]
  rw [ite_eq_right (lt_irrefl (k+1))] at act
  exact act

end Printer
end GMP.Panels.FrozenChart
