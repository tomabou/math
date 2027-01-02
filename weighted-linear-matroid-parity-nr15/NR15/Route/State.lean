import NR15.Anchor.Act
import NR15.Anchor.Double
import NR15.Terrain.Mass
import NR15.Terrain.Day
import NR15.Payments.Plan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

/-- A row contains the numbers, mutable tables and ordinary masks kept
between two invocations of the search.  The witness for optimal completion
of a mask is a separate parameter of the invariant. -/
structure Row (F : Type) [Field F] [DecidableEq F] where
  w : ℕ
  n : ℕ
  d : ℕ
  age : ℕ
  c : Mem ℕ
  y : Bunch F
  b : Port.Book F
  nz : NeZero n

instance (s : Row F) : NeZero s.n := s.nz

abbrev Code (F : Type) := ℕ × ℕ × ℕ × ℕ × Mem ℕ × Bunch F × Port.Book F

def Row.pack (s : Row F) : Code F := (s.w,s.n,s.d,s.age,s.c,s.y,s.b)

def Row.read (x : Code F) : Row F :=
  ⟨x.1,max 1 x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2,⟨by omega⟩⟩

@[simp] theorem Row.round (s : Row F) : Row.read s.pack = s := by
  have h : 1 ≤ s.n := NeZero.pos s.n
  simp only [read,pack,max_eq_right h]

def history (t : Stage F) (s : Row F) (K : Selection t.pairs) : Sheet t :=
  ⟨shadow t s.b K,(Port.view t s.b).chosen,s.w,s.age,s.c⟩

def Row.later (s : Row F) (c : Mem ℕ) (y : Bunch F) (b : Port.Book F) : Row F :=
  {s with age := s.age+1, c := c, y := y, b := b}

structure Panel (a : Design) (t : Stage F) (s : Row F) (S₀ : Selection t.rows) : Prop where
  floor : Floor a t s.w s.n s.d
  dim : s.n = 2*(t.pairs+S₀.card)
  small : S₀.card ≤ s.d
  left : S₀.Nonempty

structure Condition (a : Design) (t : Stage F) (s : Row F) (S₀ : Selection t.rows)
    (K : Selection t.pairs) : Prop extends Panel a t s S₀ where
  well : Well t s.b K
  seat : ∃ task : Reprice.Task (Ordinary.Name t.pairs S₀) s.n,
    Seat t (pitch a t s.w s.d) 0 s.c task s.y s.b K
  safe : Stack.Safe a.d s.age s.y.2.2

def index (a : Design) (t : Stage F) (s : Row F) := latest (a.P (radius t)) s.c a.d

structure Active (a : Design) (t : Stage F) (s : Row F) (S₀ : Selection t.rows)
    (K : Selection t.pairs) : Prop extends Condition a t s S₀ K where
  phase : Period t a.n s.w s.age (shadow t s.b K)
  fresh : Fresh (a.P (radius t)) a.d s.c
  wide : (history t s K).wide

structure Current (a : Design) (t : Stage F) (s : Row F) (S₀ : Selection t.rows)
    (K : Selection t.pairs) : Prop extends Active a t s S₀ K where
  soon : index a t s + a.D < a.d


end NR15.Route
