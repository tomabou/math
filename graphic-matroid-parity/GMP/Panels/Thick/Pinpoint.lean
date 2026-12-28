import GMP.Panels.Thick.Terminals

/-!
# Charging one corrected-coordinate query

The lookup borrows one one-dimensional array of prefix counts and the
frozen forest, then returns both. Everything else is a fixed sequence
of scalar operations. No bound on the input address is used in the
proof that ownership is preserved.
-/

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}


abbrev Forest := Array Tree.Row

def listedAt (z : Offering.Roll × Sparse × ℕ) := Index.listed z.1 z.2.1 z.2.2
def recordAt (z : Edition × ℕ) := detail z.1 z.2
def listedFormula : Formula Bit listedAt := Index.readCode
def recordFormula : Formula Bit recordAt := by
  change Formula Bit (fun z : Edition × ℕ =>
    let h := listedAt (z.1.2.1.1,z.1.2.1.2.2.1,z.2)
    h.2.2.1)
  fixed_formula [listedFormula]

def prime (z : Edition × Legend) := mainExit z.1 z.2
def first (z : Edition × Legend) := privateIn z.1 z.2

def primeCode : Formula Bit prime := by
  change Formula Bit (fun z : Edition × Legend =>
    let h := recordAt (z.1,z.2.1.1)
    (decide (0 < z.2.1.1) && decide (0 < h.2.2.2))
      && z.2.1.2.2 && decide (z.2.2.1 = 3))
  fixed_formula [recordFormula]

def firstCode : Formula Bit first := by
  change Formula Bit (fun z : Edition × Legend =>
    let h := recordAt (z.1,z.2.1.1)
    (decide (0 < z.2.1.1) && decide (0 < h.2.2.2))
      && (!z.2.1.2.2) && decide (z.2.1.2.1 = h.2.2.2+1))
  fixed_formula [recordFormula]

def decideAt (z : (Edition × Legend) × Plugs.Units) := choose z.1.1 z.1.2 z.2
def decideCode : Formula Bit decideAt := by
  change Formula Bit (fun z : (Edition × Legend) × Plugs.Units =>
    let h := recordAt (z.1.1,z.1.2.1.1)
    if prime z.1 then z.2 else
      if first z.1 then (h.2.1,0) else (0,0))
  fixed_formula [primeCode, firstCode, recordFormula]

def stampAt (z : Forest × ℕ) := Measure.stampAt z.1 z.2
def imageAt (z : Forest × Plugs.Units) := plates z.1 z.2
def readRaw (z : Forest × Plugs.Units × Plugs.Units) := raw z.1 z.2.1 z.2.2
def stampFormula : Formula Bit stampAt := Measure.stampCode
def imageCode : Formula Bit imageAt := by
  change Formula Bit (fun z : Forest × Plugs.Units =>
    (stampAt (z.1,z.2.1),stampAt (z.1,z.2.2)))
  fixed_formula [stampFormula]
def rawCode : Formula Bit readRaw := by
  change Formula Bit (fun z : Forest × Plugs.Units × Plugs.Units =>
    Rays.inner (imageAt (z.1,z.2.1),imageAt (z.1,z.2.2)))
  fixed_formula [Rays.innerCode, imageCode]

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}


def times (z : Bit × Bit) := z.1 * z.2
def timesCode : Formula Bit times := ⟨fun z => Cost.fmul z.1 z.2,by certify_cost,fun _ => rfl⟩

def coef (z : Offering.Roll × Sparse × ℕ × ℕ) := Index.coefficient z.1 z.2.1 z.2.2.1 z.2.2.2
def coefCode : Formula Bit coef := Index.coefCode

def applied : Formula Bit applyUnit := by
  unfold applyUnit
  fixed_formula [Measure.weightCode]

abbrev Arguments :=
  (Forest × Offering.Roll × Sparse) × (ℕ × ℕ × Plugs.Units) × Paper × Bit
def selected (z : Arguments) := select z.1.1 z.1.2.1 z.1.2.2
  z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2.1 z.2.2.2

def selectCode : Formula Bit selected := by
  change Formula Bit (fun z : Arguments =>
    let a := if z.2.2.1.1.1=0 then (0 : Bit) else readRaw (z.1.1,z.2.1.2.2,z.2.2.1.2.2)
    let t := coef (z.1.2.1,z.1.2.2,z.2.1.1,z.2.2.1.2.1)
    (applyUnit (z.2.1.2.1, Rays.plus (z.2.2.2,times (a,t))), applyUnit (z.2.2.1.2.1,a)))
  fixed_formula [rawCode,coefCode,applied,Rays.plusCode,timesCode]

abbrev Page := Library × Navigation.Atlas × Edition × Legend
def turn (z : Page) := pickAt z.1 z.2.1 z.2.2.1 z.2.2.2
def turnCode : Formula Bit turn := by
  change Formula Bit (fun z : Page =>
    let l := z.2.2.2
    let h := recordAt (z.2.2.1,l.1.1)
    let q := rapidIndex ((z.1.1.2.2,z.2.1.2.2.1),z.2.1.1.2,h.1.2,l.2.2.1)
    let ix := Index.key z.2.1.1.2 l.1.1 q l.2.2.2
    let seen := listedAt (z.2.2.1.2.1.1,z.2.2.1.2.1.2.2.2,ix)
    seen.2.2.2)
  fixed_formula [recordFormula,rapidCode,listedFormula]

abbrev Card := (Page × Forest × Plugs.Units) × Bit
def corrected (z : Card) :=
  choose z.1.1.2.2.1 z.1.1.2.2.2
    (residue z.1.1.1 z.1.1.2.1 z.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.1.2.2 z.2)

def correct : Formula Bit corrected := by
  change Formula Bit (fun z : Card =>
    let h := recordAt (z.1.1.2.2.1,z.1.1.2.2.2.1.1)
    let p := turn z.1.1
    let u := selected ((z.1.2.1,z.1.1.2.2.1.2.1.1,z.1.1.2.2.1.2.1.2.1),
      (z.1.1.2.2.2.1.1,h.2.1,z.1.2.2),p,z.2)
    decideAt (z.1.1.2.2,u))
  fixed_formula [recordFormula,turnCode,selectCode,decideCode]

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}


def polarityIndex (z : Forest × Bool × ℕ) := firstSide z.1 z.2.1 z.2.2

def polarityCode : Formula Bit polarityIndex := by
  let h : Formula Bit (fun z : Forest × Bool × ℕ =>
      decide ((Tree.row z.1 z.2.2).1.toNat = z.2.1.toNat)) := by fixed_formula
  refine ⟨h.run,h.check,?_⟩
  intro z
  rw [h.value]
  unfold polarityIndex firstSide
  cases z.2.1 <;> cases (Tree.row z.1 z.2.2).1 <;> rfl

def memberAt (z : Sparse × ℕ) := Index.tally z.1 z.2
def memberCode : Formula Bit memberAt := Index.tallyCode

def project (z : (Forest × Sparse) × Bool × Plugs.Units × Plugs.Units) :=
  publish z.1.1 (Index.tally z.1.2) z.2.1 z.2.2.1 z.2.2.2

def projectCode : Formula Bit project := by
  change Formula Bit (fun z : (Forest × Sparse) × Bool × Plugs.Units × Plugs.Units =>
    let b := z.2.1
    let u := z.2.2.1
    let v := z.2.2.2
    let old := (if memberAt (z.1.2,u.1) then 0 else u.1,
      if memberAt (z.1.2,u.2) then 0 else u.2)
    let fresh := (if polarityIndex (z.1.1,b,v.1) then 0 else v.1,
      if polarityIndex (z.1.1,b,v.2) then 0 else v.2)
    (Cords.sign (b,old),Cords.sign (b,fresh)))
  fixed_formula [memberCode,polarityCode,Cords.signCode]

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


abbrev Body (W : Type) := ShelfDay W Navigation.Atlas Edition
abbrev Form (W : Type) := Body W × Thick.Query × Legend

def width (z : Form W) := slices z.1.2.1
def home (z : Body W) := z.1.1.1.2.1.1
def guides (z : Body W) := z.1.1.1.2.2

abbrev Rem (W : Type) :=
  (((ℕ × ℕ) × Tour.Points × Source) × W) × Navigation.Atlas ×
    (Offering.Roll × Index.Book) × Sparse × (Bool × ℕ) × (ℕ × Bool) × ℕ × ℕ × ℕ

def unfoldDay (z : Form W) : Rem W × Stand :=
  (((((z.1.1.1.1.1,z.1.1.1.1.2.1.2,guides z.1),z.1.1.1.2)),z.1.1.2,z.1.2.2.1,
       z.1.2.2.2.2,(z.2.1.1,z.2.1.2.1),z.2.2.1.2,z.2.2.2),
    z.1.2.2.2.1,z.1.2.1,z.2.2.1.1,home z.1,z.2.1.2.2)

def foldDay (z : Rem W × Stand) : Form W :=
  (((((z.1.1.1.1,(z.2.2.2.2.1,z.1.1.1.2.1),z.1.1.1.2.2),z.1.1.2),z.1.2.1),
      z.2.2.1,z.1.2.2.1,z.2.1,z.1.2.2.2.1),
    (z.1.2.2.2.2.1.1,z.1.2.2.2.2.1.2,z.2.2.2.2.2),
    (z.2.2.2.1,z.1.2.2.2.2.2.1),z.1.2.2.2.2.2.2)

theorem unfold_move : Move Bit (unfoldDay (W := W)) := by
  unfold unfoldDay guides home
  certify_cost

theorem fold_move : Move Bit (foldDay (W := W)) := by
  unfold foldDay
  certify_cost

def weigh : Code (width (W := W)) (fun z =>
    Measure.single z.1.2.1 z.2.2.1.1 (home z.1) z.2.1.2.2 z.1.2.2.2.1) :=
  weighted.refocus (u := width (W := W)) (front := unfoldDay (W := W)) (rear := foldDay (W := W))
    unfold_move fold_move (fun _ => rfl) (fun _ => le_rfl)

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


def reduced (z : Form W) : Plugs.Units :=
  shortAt (guides z.1).1 z.1.1.2 (home z.1) z.1.2 z.2.2 z.2.1.2.2

def extract (z : Form W × Bit) : Card :=
  ((((guides z.1.1).1,z.1.1.1.2,z.1.1.2,z.1.2.2),home z.1.1,z.1.2.1.2.2),z.2)

def reduce : Code (width (W := W)) reduced := by
  let ext : View Bit (extract (W := W)) := by
    unfold extract guides home
    certify_cost
  exact (weigh (W := W)).after (g := fun z => corrected (extract z))
    (Formula.focus ext correct)

def evenWord (z : Source × ℕ) := decide ((readAt z.1.2 z.2).level % 2 = 0)
def evenCode : Formula Bit evenWord := by
  unfold evenWord
  fixed_formula

def answer (z : Form W) : Four :=
  project ((home z.1,z.1.2.2.1.2.1),evenWord (guides z.1,z.2.1.2.1),z.2.1.2.2,reduced z)

def present : Formula Bit (fun z : Form W × Plugs.Units =>
    project ((home z.1.1,z.1.1.2.2.1.2.1),evenWord (guides z.1.1,z.1.2.1.2.1),
      z.1.2.1.2.2,z.2)) := by
  change Formula Bit (fun z : Form W × Plugs.Units =>
    let b := evenWord (guides z.1.1,z.1.2.1.2.1)
    project ((home z.1.1,z.1.1.2.2.1.2.1),b,z.1.2.1.2.2,z.2))
  unfold guides home
  fixed_formula [evenCode, projectCode]

attribute [local irreducible] project reduced

def emit : Code (width (W := W)) answer := by
  have e := Code.after (reduce (W := W)) (present (W := W))
  unfold answer
  exact e

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


def spin {X Y : Type} {w : X → ℕ} {f : X → Y}
    (p : Code w f) {front : T₁ → X} {rear : X → T₁}
    (pre : Move Bit front) (post : Move Bit rear) (round : ∀ z, rear (front z) = z) :
    Code (fun z => w (front z)) (fun z => f (front z)) where
  run z := p.run (front z)
  value _ := p.value _
  checked := by
    have h := Checked.output (.input pre p.checked) (.split post .arg)
    simpa only [GMP.Reduction.ArrayCode.keep,round] using h
  time := p.time.change front (fun _ => le_rfl)

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


abbrev Prompt (W : Type) := Body W × Thick.Query

def pose (z : Prompt W) : Source × Bool × ℕ :=
  (guides z.1,z.2.1,z.2.2.1)

theorem visible : View Bit (pose (W := W)) := by
  unfold pose guides
  certify_cost

def area (z : Prompt W) := slices z.1.2.1
def join (z : Prompt W × Legend) : Form W := (z.1.1,z.1.2,z.2)

def bulletin (z : Prompt W) := answer (join (z,label (pose z)))

attribute [local irreducible] answer

def print : Code (area (W := W)) bulletin := by
  let p := Code.fixed (area (W := W)) (Formula.focus (visible (W := W)) labelCode)
  let q := spin (emit (W := W)) (front := join (W := W))
    (rear := fun z : Form W => ((z.1,z.2.1),z.2.2))
    .assoc .unassoc (fun _ => rfl)
  unfold bulletin
  exact p.bind q

def strip {X Y Z : Type} {w : X × Y → ℕ} {f : X × Y → Z}
    (p : Code w f) : Routine Bit (X × Y) (X × Z) where
  run z := keep z.1 (p.run z)
  checked := by
    have u := Checked.output p.checked
      (q := fun z : (X × Y) × Z => (z.1.1,z.2)) (.split .fst .arg)
    exact u

def pinpoint : Routine Bit (Prompt W) (Body W × Four) :=
  strip (print (W := W))

theorem pinpoint_value (z : Prompt W) : (pinpoint.run z).1 = (z.1,bulletin z) := by
  exact congrArg (fun v => (z.1,v)) (print.value z)

end GMP.Panels.Thick.Correct
