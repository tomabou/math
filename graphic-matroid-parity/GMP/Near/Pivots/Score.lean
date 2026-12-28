import GMP.Near.Pivots.Reply
import GMP.Near.Pivots.Install
import GMP.Near.Pivots.Ordinary

/-!
# Reading the query faces

A location contains a global row name and two units from the library.
Both queries retain the library of initial marks and the tour.
-/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Sheet Deck Ranks Letters Path Column)


abbrev Location (X : Type) := Bundle × Origin × X

variable {X Y Z : Type} {f : Location X → Y} {op : Bundle × Y → Run Z}

def turn (g : Formula Bit f) (op : Bundle × Y → Run Z) :=
  Fixed.pass g.run (fun z => op (z.1.1,z.2))

theorem checkedTurn (g : Formula Bit f) (v : Checked Bit (fun z => keep z (op z))) :
    Checked Bit (fun z => keep z (turn g op z)) := by
  have pre : Move Bit (fun z : Location X × Y => (z.1.2,z.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : (Origin × X) × Bundle × Y =>
      ((z.2.1,z.1),z.2.2)) := by certify_cost
  exact checkedCompute g (checkedFocus pre post (fun _ => rfl) v)

theorem turn_spec (g : Formula Bit f) (op : Bundle × Y → Run Z) :
    ∃ C : ℕ, ∀ (w : Location X) (P : Z → Prop) (A : ℕ),
      (P (op (w.1,f w)).1 ∧ (op (w.1,f w)).2 ≤ A*Replay.access w.1.1.1) →
      P (turn g op w).1 ∧ (turn g op w).2 ≤ (C+A)*Replay.access w.1.1.1 := by
  obtain ⟨B,fare⟩ := g.bounded
  refine ⟨B+1,?_⟩
  intro w P A h
  have small := fare w
  have pos : 0 < Replay.access w.1.1.1 := Nat.succ_pos _
  have := Nat.mul_le_mul_left (B+1) pos
  simp only [turn,Fixed.pass,Cost.bind,g.value]
  refine ⟨h.1,?_⟩
  rw [Nat.add_mul]
  omega

abbrev Visit := ℕ × Axis.Face × Axis.Face
abbrev Tilt := Bool × Axis.Face
abbrev Message := ℕ × (Tilt × Tilt) × ℕ × ℕ

def convert (z : Location Visit) :=
  let d := z.2.2.1
  let top := d+1
  (inspect (z.2.1,false,top,z.2.2.2.1),inspect (z.2.1,true,d,z.2.2.2.2))

def signal (z : Origin × ℕ × Tilt) :=
  let top := z.2.1+1
  (z.2.2.1,inspect (z.1,false,top,z.2.2.2))

def translate (z : Location Message) : Form :=
  let d := z.2.2.1
  ((signal (z.2.1,d,z.2.2.2.1.1),signal (z.2.1,d,z.2.2.2.1.2)),z.2.2.2.2)

def convertCode : Formula Bit convert := by fixed_formula [inspectCode]
def signalCode : Formula Bit signal := by fixed_formula [inspectCode]
def translateCode : Formula Bit translate := by fixed_formula [signalCode]

def inspectPair := turn convertCode contact
def askPair := turn translateCode broadcast

theorem checkedInspect : Checked Bit (fun z => keep z (inspectPair z)) :=
  checkedTurn convertCode checkedContact

theorem checkedChoose : Checked Bit (fun z => keep z (askPair z)) :=
  checkedTurn translateCode checkedBroadcast

end GMP.Near.Pivots

/-! # Live physical and virtual faces have the same interface -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}


structure Shown (b : Bool) (e : h.Badge) (v : Axis.Face) : Prop where
  index : v.1 = e.row.val
  units : h.Shows v.2 (h.stencil (h.socket b e))

theorem Shown.real {w : Row n m} (stamp : h.Stamped b w v₁) :
    Shown b (h.realToken w) v₁ := ⟨by rw [h.real_row]; exact stamp.1,stamp.2⟩

structure Attends (B : h.Bag) (ε : Bool) (d : ℕ) (b : Bool)
    (e : h.Badge) (v : Axis.Face) : Prop extends Shown b e v where
  live : B.sense ε e.row
  grade : h.rank e.row = d

theorem Attends.tagged (w : Attends B ε d b e v₁) (P : Tour.Points) :
    ThinFace P b d e (Near.Pivots.inspect (h.thinOrigin P,b,d,v₁)) := by
  refine ⟨B.known w.live,w.grade,v₁.2,w.units,?_⟩
  rw [thinToken,← w.index]

def Sending (B : h.Bag) (ε : Bool) (d : ℕ) (x : Column h.Badge) (s : Tilt) :=
  s.1 = x.1 ∧ (x.1 = true → Attends B ε (d+1) false x.2 s.2)

namespace Itinerary.Tape

variable (rec : T.Tape ε B ℓ P d out z p)
include rec


theorem reaches (w : Sending B ε d c₁ s₁) :
    Near.Pivots.Loud (T.sequence ε d) p c₁ (Near.Pivots.signal (h.thinOrigin P,d,s₁)) := by
  refine ⟨w.1,fun e => ?_⟩
  exact rec.high (w.2 e).live ((w.2 e).tagged P)

end Itinerary.Tape
end GMP.Panels.FrozenChart

/-! # Uniform time of physical queries -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}


namespace Itinerary.Tape

attribute [local irreducible] Near.Pivots.contact Near.Pivots.broadcast

def Single (C : ℕ) :=
  ∀ {n m k d : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {B : h.Bag} {P : Tour.Points}
    {T : h.Itinerary} {ℓ : Tracks.Ledger G} {ε : Bool}
    {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}
    {e f : h.Badge} {v₁ v₂ : Axis.Face},
    T.Tape ε B ℓ P d out z p →
    Attends B ε (d+1) false e v₁ → Attends B ε d true f v₂ →
    let u := Near.Pivots.inspectPair (p,h.thinOrigin P,d,v₁,v₂)
    u.1 = B.table (h.upperPort e) (h.lowerPort f) ∧ u.2 ≤ C*Near.Replay.access p.1.1

theorem single : ∃ C, Single C := by
  obtain ⟨C,run⟩ := Near.Pivots.contact_spec
  obtain ⟨D,entry⟩ := Near.Pivots.turn_spec Near.Pivots.convertCode Near.Pivots.contact
  refine ⟨D+C,?_⟩
  intro n m k d G s t a h B P T ℓ ε out p z e f v₁ v₂ rec left right
  have x := left.tagged P
  have y := right.tagged P
  obtain ⟨eq,cost⟩ := run rec.loaded (rec.high left.live x) (rec.low right.live y) (rec.before x y)
  exact entry (p,h.thinOrigin P,d,v₁,v₂)
    (fun b => b = B.table (h.upperPort e) (h.lowerPort f)) C
    ⟨eq.trans (rec.after left.live left.grade right.live right.grade),cost⟩

def Double (C : ℕ) :=
  ∀ {n m k d : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {B : h.Bag} {P : Tour.Points}
    {T : h.Itinerary} {ℓ : Tracks.Ledger G} {ε : Bool}
    {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}
    {c₁ c₂ : Column h.Badge} {s₁ s₂ : Tilt} {ρ j : ℕ},
    T.Tape ε B ℓ P d out z p →
    Sending B ε d c₁ s₁ → Sending B ε d c₂ s₂ → ρ < Near.Replay.span ℓ.time →
    let u := Near.Pivots.askPair (p,h.thinOrigin P,d,(s₁,s₂),ρ,j)
    Near.Pivots.Reply (T.sequence ε d) p c₁ c₂ ρ j u.1 ∧ u.2 ≤ C*Near.Replay.access p.1.1

theorem double : ∃ C, Double C := by
  obtain ⟨C,run⟩ := Near.Pivots.broadcast_spec
  obtain ⟨D,entry⟩ := Near.Pivots.turn_spec Near.Pivots.translateCode Near.Pivots.broadcast
  refine ⟨D+C,?_⟩
  intro n m k d G s t a h B P T ℓ ε out p z c₁ c₂ s₁ s₂ ρ j rec left right small
  rw [← rec.size_eq] at small
  exact entry (p,h.thinOrigin P,d,(s₁,s₂),ρ,j)
    (Near.Pivots.Reply (T.sequence ε d) p c₁ c₂ ρ j) C
    (run rec.loaded (rec.reaches left) (rec.reaches right) small)

end Itinerary.Tape
end GMP.Panels.FrozenChart

/-!
# Testing a pair of columns on an ordinary live row

The rectangle number determines the two orientations. The part that
depends on the selected point dictionary is the equality in the final
hypothesis. The provisional comparison need only be used on rows from
the permitted colors.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open GMP.Plugs GMP.Queries GMP.Cost
open GMP.Near.Pivots (Line Token Origin Bundle)


variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B : h.Bag}
  {e f : h.Badge} {L : Library} {rot : ℕ → ℕ}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
  {u v : Plugs.Units} {ε b : Bool} {r : Row n m} {x y : Token}
  {out : Axis.Tape} {p : Bundle} {z : Near.Replay.Ranks}

attribute [local irreducible] FrozenChart.pack

open GMP.Near.Pivots (Tilt)
open GMP.Near.Replay (Column)

variable {v₁ v₂ : Axis.Face} {s₁ s₂ : Tilt} {c₁ c₂ : Column h.Badge} {ρ : ℕ}


def lowerWords (n d : ℕ) (u : Units) :=
  Cords.leaves (n,Cords.sign (decide (d%2 = 0),u))

def upperWords (n d : ℕ) (s : Tilt) :=
  if s.1 then lowerWords n (d+1) s.2.2 else Cords.empty n

def initialPair (P : Tour.Points) (n d : ℕ) (v : Units) (s₁ s₂ : Tilt) :=
  Cords.both (Tour.rankAt P) (lowerWords n d v) (upperWords n d s₁,upperWords n d s₂)

def baseRanks (P : Tour.Points) (n d : ℕ) (v : Units) :=
  Near.Contact.ranked (P,lowerWords n d v)

noncomputable def currentAt (B : h.Bag) (c : Column h.Badge) (f : h.Badge) :=
  if c.1 then B.table (h.upperPort c.2) (h.lowerPort f) else 0

namespace Itinerary.Tape

variable (rec : T.Tape ε B ℓ P d out z p)
include rec


theorem old (a₁ : Sending B ε d c₁ s₁) (row : Attends B ε d true f v₁)
    (apart : c₁.1 = true → h.Apart c₁.2.row f.row) :
    Near.Replay.column (T.sequence ε d) c₁ 0 f =
    Cords.touch (Tour.rankAt P) (lowerWords n d v₁.2) (upperWords n d s₁) := by
  unfold Near.Replay.column upperWords
  rw [a₁.1]
  split
  next live =>
    change ((T.spot 0).view ε).physical.A c₁.2 f = _
    rw [rec.flight.start]
    have eq := rec.base.apart ε ((a₁.2 live).tagged P) (row.tagged P) (apart live)
    exact eq.symm
  exact (Cords.padded n).symm

theorem current (a₁ : Sending B ε d c₁ s₁) (row : Attends B ε d true f v₁) :
    Near.Replay.column (T.sequence ε d) c₁ p.1.1.1 f = currentAt B c₁ f := by
  unfold Near.Replay.column currentAt
  split
  next live => exact rec.after (a₁.2 live).live (a₁.2 live).grade row.live row.grade
  exact rfl

theorem score {j : ℕ} {choice : Near.Aggregate.Choice}
    (a₁ : Sending B ε d c₁ s₁) (a₂ : Sending B ε d c₂ s₂)
    (row : Attends B ε d true f v₁) (ordinary : h.suspended f.row = false)
    (apart₁ : c₁.1 = true → h.Apart c₁.2.row f.row)
    (apart₂ : c₂.1 = true → h.Apart c₂.2.row f.row)
    (receipt : Near.Pivots.Reply (T.sequence ε d) p c₁ c₂ ρ j choice)
    (raw : Near.Replay.flag b + Near.Replay.bonus p.1.1 (baseRanks P n d v₁.2) ρ =
      initialPair P n d v₁.2 s₁ s₂) :
    Near.Replay.accepts p.1 (Near.Aggregate.copy choice b) (baseRanks P n d v₁.2) ↔
      currentAt B c₁ f + currentAt B c₂ f ≠ 0 := by
  rw [← rec.current a₁ row,← rec.current a₂ row]
  refine receipt.score (rec.low row.live (row.tagged P)).live
    (rec.last ⟨row.live,row.grade,ordinary⟩ (row.tagged P)) ?_
  rw [rec.old a₁ row apart₁,rec.old a₂ row apart₂,raw,initialPair,Cords.split_columns]

end Itinerary.Tape
end GMP.Panels.FrozenChart
