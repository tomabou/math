import GMP.Thresholds.Change

/-!
# The lower family of a two-period schedule

The raw coordinates have eight tokens per row and sixteen per
column pair. The three procedures here return permanent tokens.
Conversion to ranks uses the translation lists of the opening date.
-/

namespace GMP.Queries.Depth

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item Cuts)
open Keys (Bit)
open Ranks (Port CutAt)
open GMP.Panels.Dispatch (Request)
open Levels Channels
open Tracks (Badge Pairs Signal Sides Ledger Source Memory span)

variable {n m Q bits d b h L t i j x H : ℕ} {G : Instance (Fin n) (Fin m)}
  {D : Data} {a : Times} {R E V : Type}
  {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
  {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open Thresholds (Book Journal level Follows Listed)
open Ranks (RowAt ColAt)
open Ranks.Port (result)
open Schedule (Picture ViewAt Relevant)
open GMP.Structures.Generation (WithState)

abbrev Row := Tuple 3
abbrev Pair := Tuple 4
abbrev Choice := Tracks.Twins × Pair

structure Feed (E : Type) where
  row : WithState E (ℕ × Badge) Row
  col : WithState E ColAt Choice
  mark : WithState E (ℕ × ℕ × ℕ) Pair
  getRow : Checked Bit row
  getCol : Checked Bit col
  getMark : Checked Bit mark
  rate : ℕ → ℕ
  poly : Poly rate

def stamp (i : ℕ) : Row := (Tracks.tag i,Anchor.zero 2)
def ticket (u : Tracks.Twins) : Pair := (Tracks.request u,Anchor.zero 3)

def rank (l : Ledger G) (i : ℕ) := Tracks.rank (room n m) (l.pos i)

def label (l : Ledger G) (i : ℕ) (x : Item Badge) (v : Row) : Row :=
  if Classes.family x.1 then stamp x.2.2.1 else Tracks.applyRanks (rank l i) 3 v

def key (l : Ledger G) (i c : ℕ) (v : Choice) : Pair :=
  if Classes.family c then ticket v.1 else Tracks.applyRanks (rank l i) 4 v.2

def point (l : Ledger G) (i j : ℕ) (v : Pair) :=
  (Anchor.select 4 (Tracks.applyRanks (rank l i) 4 v,j)).1

def resolve (z : Data × ℕ × ℕ × Choice) : Run (Data × Pair) :=
  branch (Tracks.select z.2.2.1)
    (fun _ => ret (z.1,ticket z.2.2.2.1))
    (fun _ => Tracks.ranks 4 (z.1,z.2.1,z.2.2.2.2))

theorem resolve_checked : Checked Bit resolve := by
  unfold resolve ticket Tracks.request Tracks.terms
  certify_cost [Tracks.select_expr,Tracks.ranks_checked 4]

theorem resolve_spec (seen : l.Sees Q bits D) (hi : i ≤ l.time) (c : ℕ) (v : Choice) :
    result (resolve (D,i,c,v)) D (key l i c v) (Tracks.price 4 (travelCost bits)+6) := by
  have ok := seen.ranks hi 4 v.2
  have := ok.2
  cases hc : Classes.family c <;>
    simp only [result,resolve,Tracks.select_eq,branch,ret,key,hc,Bool.false_eq_true,↓reduceIte]
  · exact ⟨ok.1,by omega⟩
  exact ⟨trivial,by omega⟩

end GMP.Queries.Depth

