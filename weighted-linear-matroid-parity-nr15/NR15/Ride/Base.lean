import NR15.Boundary.Turn
import NR15.Flag.Prune
import NR15.Flag.RailMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ride


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR53.Phase NR53.Substitute.Pool NR15.Boundary
variable {b a : Port.Book F} {K J Z : Selection t.pairs}

def tree (t : Stage F) (b : Port.Book F) : TreeData := (t.a.2.2.2.1,b.2.1)

def rates (t : Stage F) (b : Port.Book F) :=
  tab (0:ℤ) t.pairs fun i => t.array.2.2 i - if b.2.2.1 i then 4 else 0

/-- The paid algorithm stores the displayed set. Only the proof uses a
completion of that display on contracted blocks. -/
def shadow (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) : t.Snapshot :=
  {Port.view t b with chosen := K}

structure Well (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) : Prop where
  prepared : Prepared t.array.matrix t.charge (shadow t b K)
  simple : (shadow t b K).dual.Simple (shadow t b K).live

local notation "U" => shadow t b K
local notation "S" => Snapshot.live (shadow t b K)
local notation "D" => Snapshot.dual (shadow t b K)

theorem vertices (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) :
    (shadow t b K).vertices = (shadow t b K).dual.live.card + 1 :=
  congrArg Nat.succ (live_count t.rows (tree t b)).symm

theorem masks (i : Fin t.rows) : b.1.2 i.val = true ↔ i ∈ S :=
  Substitute.Pool.chosen_iff.symm

theorem charged (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) :
    (fun i : Fin t.pairs => rates t b i.val) = markedCost t.charge (shadow t b K).marks := by
  funext i
  rw [rates,tab_in _ _ i.isLt]
  change t.array.weight i - _ = _
  rw [t.work]
  exact Stage.charge_diff t.charge b.2.2.1 i

theorem Well.layout (w : Well t b K) (e : 0 < (S).card) :
    ∃ G : Locations t.rows (tree t b).1 (count (tree t b)+1), ForSet t.rows (tree t b) S G := by
  have h := w.prepared.valid.basis.2
  have k := t.full.2
  rw [card_empty] at k
  have parity (u v w d : ℕ) (a : 2*u+v=d) (b : 2*w+0=d) : v%2=0 := by omega
  exact Forest.layout t.rows (tree t b) S w.prepared.nested w.prepared.valid.odd w.simple
    (parity _ _ _ _ h k) e

theorem Well.pending (w : Well t b K) (e : 0 < (S).card) :
    Tail.pending U ≤ 3*(S).card := by
  obtain ⟨G,g⟩ := w.layout e
  have j : (U).vertices ≤ 2*(S).card := g.reduced.vertices.2
  unfold Tail.pending
  omega


end NR15.Ride
