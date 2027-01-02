import NR53.ArmInsert
import NR53.GrowShelf
import NR53.ShortLane
import NR53.BudLedger
import NR53.HIDesk

/-! The representation used at both nested loops. A frame holds
dimensions and the input order, flags for untouched original names,
the numerical chart, the union forest and the live slot arrays. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}

def span (p r N : ℕ) := 2*p+r+2*(N+1)
def depth (p r N : ℕ) := logFactor (span p r N)

theorem card_span (p r N : ℕ) : Fintype.card (Vertex p r (N+1)) = span p r N := by
  simp [span,Vertex]; ring

abbrev Guidebook := (ℕ × ℕ × ℕ) × ℕ × Mem Bool × Ids
abbrev ChartData (F : Type) := (ℕ × Ledger) × Grid F × Ids
abbrev Frame (F : Type) := Guidebook × Mem Bool × ChartData F × ForestData × Shelves

def plain (b : Guidebook) := b.1.1
def heightOf (b : Guidebook) := b.1.2.1
def stash (b : Guidebook) := b.1.2.2
def widthOf (b : Guidebook) := span (plain b) (heightOf b) (stash b)
def baseAt (b : Guidebook) (i : ℕ) := atBase (plain b) (heightOf b) b.2.2.1 i
def mateAt (b : Guidebook) (i : ℕ) := partner (plain b) (heightOf b) i

def newId (b : Guidebook) (i : ℕ) (v : Bool) :=
  2*plain b + heightOf b + 2*(i%(stash b+1)) + leg v

def makePin (b : Guidebook) (m i j : ℕ) : Pin :=
  let u := baseAt b i
  ((i,j),(newId b m (!u),newId b m u),u)

def chart (u : Frame F) := u.2.2.1
def shelves (u : Frame F) := u.2.2.2.2
def index (u : Frame F) := readIndex u.1.2.1 u.2.2.2.1 (shelves u)
def wrap (u : Frame F) : Desk (Frame F) := (0,(shelves u).1,blank,blank,u)

structure Caption (J : Selection p) (S : Selection r) (N : ℕ) (b : Guidebook) : Prop where
  dims : b.1 = (p,r,N)
  levels : b.2.1 = depth p r N
  basis : ∀ i : Fin p, (b.2.2.1 i.val = true ↔ i ∈ J)
  names : b.2.2.2 = Tape.raw ident (cfg J S N).input

structure Displays (J : Selection p) (S : Selection r) (N : ℕ)
    (s : Arena F p r N) (u : Frame F) : Prop where
  book : Caption J S N u.1
  unseen : ∀ i ∈ (cfg J S N).input, u.2.1 (ident i) = (!s.known i && !s.labeled i)
  used : (chart u).1.1 = s.used
  numeric : gridOK ident s.A (chart u).2.1
  line : ShortLane r ident (cfg J S N) s (chart u).2.2
  block : Matches ident s u.2.2.2.1
  slots : Housed ident (cfg J S N) s (shelves u)
  log : Accounts ident s (chart u).1.2
  wide : WideLane ident (cfg J S N) s (chart u).2.2

variable {g : Guidebook} {u : Frame F}

theorem Caption.side (a : Caption J S N g) (x : Vertex p r (N+1)) :
    baseAt g (ident x) = (cfg J S N).base x := by
  simp only [baseAt,plain,heightOf,a.dims]
  exact atBase_eq a.basis x

theorem Caption.mate (a : Caption J S N g) (x : Vertex p r (N+1)) :
    mateAt g (ident x) = ident ((cfg J S N).mate x) := by
  simp only [mateAt,plain,heightOf,a.dims]
  exact partner_eq x

omit [Field F] [DecidableEq F] in
theorem Caption.pin_eq (a : Caption J S N g) (m : Vertex p r (N+1) → Bool) (i : ℕ) (used : i = s.used) :
    makePin g i (ident x) (ident y) = pin ident ((cfg J S N).make s x y m) := by
  simp only [makePin,a.side,used,pin,make,newId,plain,heightOf,stash,a.dims]
  rfl

theorem Displays.named (q : Displays J S N s u) (h : workset M N s) :
    Named ident (cfg J S N) s (index u) :=
  q.block.named ident_inj (by rw [card_span,q.book.levels]; exact le_rfl) (source h) q.slots

end NR53.Ordinary.HI
