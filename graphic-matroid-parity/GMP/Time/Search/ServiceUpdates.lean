import GMP.Time.Search.CabinSeed
import GMP.Time.Search.Agenda

/-!
# A single plant for the ordered discovery and contact grids
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

abbrev Store (X : Type) := Cabin.Store GMP.Outer.Board (Cart.Box X)
abbrev Small (X : Type) := Cabin.OmitLow GMP.Outer.Board (Cart.Box X)
abbrev Large (X : Type) := Cabin.OmitHigh GMP.Outer.Board (Cart.Box X)
abbrev Seed (X : Type) := Schedule.Code Change.Boot (Station (Store X))

def lowDock (lib : GMP.Search.Desk.Library X) : Dock GrowKey (Store X) (Small X) where
  offer := ⟨Cabin.offerLow,Cabin.checked_offerLow⟩
  close := ⟨Cabin.closeLow,Cabin.checked_closeLow⟩
  enter := ⟨Cabin.updateLow (Cart.changeLow lib),Cabin.checked_updateLow (Cart.changeLow_checked lib)⟩

def highDock (lib : GMP.Search.Desk.Library X) : Dock JoinKey (Store X) (Large X) where
  offer := ⟨Cabin.offerHigh,Cabin.checked_offerHigh⟩
  close := ⟨Cabin.closeHigh,Cabin.checked_closeHigh⟩
  enter := ⟨Cabin.updateHigh (Cart.changeHigh lib),Cabin.checked_updateHigh (Cart.changeHigh_checked lib)⟩

def plant (lib : GMP.Search.Desk.Library X) (seed : Seed X) :
    Plant (Store X) (Small X) (Large X) where
  seed := seed
  lower := lowDock lib
  upper := highDock lib
  enter := ⟨Cabin.enter (Cart.beginLow lib),Cabin.checked_enter (Cart.beginLow_checked lib)⟩
  bridge := ⟨Cabin.bridge (Cart.beginHigh lib),Cabin.checked_bridge (Cart.beginHigh_checked lib)⟩
  release := ⟨Cabin.release,Cabin.checked_release⟩

def sat (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (E : District.Config) (k : ℕ) (q : Change.Core) (B : District.Book) (V : Calendar.Clock X)
    (tag i : ℕ) (D : Shelf GrowKey) (J : Shelf JoinKey) : Station (Store X) :=
  Cabin.pack k q (GMP.Outer.board G s) (Radix.radix n) tag i (Cart.box E B V) D J

def Rows (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (q : Change.Core) :=
  q.data.rows = (Change.boot (GMP.Outer.board G s)).1.2.2.data.rows

end GMP.Search.Service

/-!
# Calendar credit attached to a physical station
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m i j r l b c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {u v w : Node n m} {R : Probe.Rows}
  {T : Body n m} {f' : Chart n m} {q' : Change.Core} {o : Change.Order} {D : Tolls.Shelf GrowKey}
  {U W : City.Signal}

variable {hot : Bool} {L : List (Node n m)} {xs : List (Node n m)}
  {live : Node n m → Bool} {lev : Node n m → ℕ} {B' : District.Book}

variable {J J' : Shelf JoinKey} {D' : Shelf GrowKey} {a d h p p' : ℕ}

variable {z' : Station (Store X)} {tag : ℕ}

inductive Cert (lib : GMP.Search.Desk.Library X) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) : ℕ → ℕ → Station (Store X) → ℕ → Prop where
  | zero {E : District.Config} {B : District.Book} {V : Calendar.Clock X} {f : Chart n m} {q : Change.Core} (rows : Rows G s q)
      (a : Before lib E B V G s 0 (q.view G s) f q) :
    Cert lib G s 0 0 (sat G s E 0 q B V 0 0 (#[],0) (#[],0))
      (hold lib E B V (q.view G s) (toll n m))
  | low {E : District.Config} {B : District.Book} {V : Calendar.Clock X} {k : ℕ} {f : Chart n m} {q : Change.Core} {i : ℕ} {D : Shelf GrowKey} {J : Shelf JoinKey} (rows : Rows G s q)
      (a : Low lib E B V G s k (q.view G s) f q i D) :
    Cert lib G s 1 k (sat G s E k q B V 1 i D J)
      (hold lib E B V (q.view G s) (lowerPay G s k (q.view G s) D))
  | high {E : District.Config} {B : District.Book} {V : Calendar.Clock X} {k : ℕ} {f : Chart n m} {q : Change.Core} {D : Shelf GrowKey} {J : Shelf JoinKey} (rows : Rows G s q)
      (a : High lib E B V G s k (q.view G s) f q J) :
    Cert lib G s 2 k (sat G s E k q B V 2 0 D J)
      (hold lib E B V (q.view G s) (upperPay G s k (q.view G s) J))

theorem first (rows : Rows G s q) (a : Before lib E B V G s 0 t f q) :
    Cert lib G s 0 0 (sat G s E 0 q B V 0 0 (#[],0) (#[],0)) (hold lib E B V t (toll n m)) := by
  obtain rfl := a.book.archive.ready.journal
  exact .zero rows a

theorem low (rows : Rows G s q) (a : Low lib E B V G s k t f q i D) :
    Cert lib G s 1 k (sat G s E k q B V 1 i D J) (hold lib E B V t (lowerPay G s k t D)) := by
  obtain rfl := a.book.archive.ready.journal
  exact .low rows a

theorem high (rows : Rows G s q) (a : High lib E B V G s k t f q J) :
    Cert lib G s 2 k (sat G s E k q B V 2 0 D J) (hold lib E B V t (upperPay G s k t J)) := by
  obtain rfl := a.book.archive.ready.journal
  exact .high rows a

def Match (lib : GMP.Search.Desk.Library X) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (tag k : ℕ) (z : Station (Store X)) :=
  ∃ p, Cert lib G s tag k z p

def start (lib : GMP.Search.Desk.Library X) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) : ℕ → Station (Store X) → Prop
  | 0 => Match lib G s 0 0
  | k+1 => Match lib G s 2 k

end GMP.Search.Service

/-!
# A credit on actual stores, independent of proof witnesses
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

def label (z : Station (Store X)) : ℕ := z.2.1.2.2.1

noncomputable def reserve (lib : GMP.Search.Desk.Library X) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (z : Station (Store X)) : ℕ :=
  sInf {p | Cert lib G s (label z) z.round z p}

namespace Cert
variable (a : Cert lib G s tag k z p)
include a

theorem status : label z = tag ∧ z.round = k := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem member : p ∈ {i | Cert lib G s (label z) z.round z i} := by
  rw [a.status.1,a.status.2]
  exact a

theorem funded : Match lib G s tag k z ∧ reserve lib G s z ≤ p :=
  ⟨⟨p,a⟩,Nat.sInf_le a.member⟩

theorem release : z.Sound G s ∧
    Cabin.release z = ((GMP.Outer.board G s,z.core),0) ∧ Rows G s z.core := by
  cases a with
  | zero rows h | low rows h | high rows h => exact ⟨⟨_,h.book.archive.ready⟩,rfl,rows⟩

end Cert

namespace Match
variable (w : Match lib G s tag k z)
include w

theorem valid : z.round = k ∧ z.Sound G s := by
  obtain ⟨_,a⟩ := w
  exact ⟨a.status.2,a.release.1⟩

theorem choose : ∃ p, Cert lib G s tag k z p ∧ reserve lib G s z = p := by
  obtain ⟨p,a⟩ := w
  have h := Nat.sInf_mem ⟨_,a.member⟩
  refine ⟨_,?_,rfl⟩
  rw [← a.status.1,← a.status.2]
  exact h

end Match

end GMP.Search.Service

/-!
# Paying both mutations from the same credit on the old store
-/

namespace GMP.Search.Service

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal Quire Purse Phase

variable {X : Type} {lib : GMP.Search.Desk.Library X} {E : District.Config} {B B' : District.Book}
  {V V' : Calendar.Clock X} {k n m i j h p tag c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t T : Body n m} {f f' : Chart n m} {q q' : Change.Core}
  {D D' : Shelf GrowKey} {J J' : Shelf JoinKey} {z : Station (Store X)} {o : Change.Order}

attribute [local irreducible] Cart.changeLow Cart.changeHigh

theorem update_low (rows : Rows G s q) (a : Low lib E B V G s k t f q i D)
    (price : reserve lib G s (sat G s E k q B V 1 i D J) =
      hold lib E B V t (lowerPay G s k t D))
    (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (head : (Core.lowerGrid G.matrix s k).First t (growKey h j))
    (done : (Core.lowerGrid G.matrix s k).act (growKey h j) t = .done T)
    (e : Move G s k t T f f' q q' o) :
    let u := (lowDock lib).enter.run (sat G s E k q' B V 1 i D J,o)
    u.1.1 = (k,q') ∧ Match lib G s 1 k u.1 ∧
      u.2+400+reserve lib G s u.1 ≤ reserve lib G s (sat G s E k q B V 1 i D J) := by
  obtain ⟨B',V',i',D',c,b,l,v⟩ := Cart.changeLow_spec a r head done e
  obtain ⟨ma,le⟩ := (low (J:=J) (show Rows G s q' from e.rows.trans rows) l).funded
  have y : (lowDock lib).enter.run (sat G s E k q' B V 1 i D J,o) =
      (sat G s E k q' B' V' 1 i' D' J,c+1) :=
    Cabin.updateLow_eq (b:=1) b
  rw [y,price]
  exact ⟨rfl,ma,by dsimp only; omega⟩

theorem update_high (rows : Rows G s q) (a : High lib E B V G s k t f q J)
    (price : reserve lib G s (sat G s E k q B V 2 0 D J) =
      hold lib E B V t (upperPay G s k t J))
    (r : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (v : J.1[J.2]? = some (joinKey h i j))
    (head : (Core.upperGrid G.matrix s k).First t (joinKey h i j))
    (done : (Core.upperGrid G.matrix s k).act (joinKey h i j) t = .done T)
    (e : Move G s k t T f f' q q' o) :
    let u := (highDock lib).enter.run (sat G s E k q' B V 2 0 D J,o)
    u.1.1 = (k,q') ∧ Match lib G s 2 k u.1 ∧
      u.2+400+reserve lib G s u.1 ≤ reserve lib G s (sat G s E k q B V 2 0 D J) := by
  obtain ⟨B',V',J',c,b,l,t'⟩ := Cart.changeHigh_spec a r v head done e
  obtain ⟨ma,le⟩ := (high (D:=D) (show Rows G s q' from e.rows.trans rows) l).funded
  have y : (highDock lib).enter.run (sat G s E k q' B V 2 0 D J,o) =
      (sat G s E k q' B' V' 2 0 D J',c+1) :=
    Cabin.updateHigh_eq (b:=2) (i:=0) b
  rw [y,price]
  exact ⟨rfl,ma,by dsimp only; omega⟩

end GMP.Search.Service

