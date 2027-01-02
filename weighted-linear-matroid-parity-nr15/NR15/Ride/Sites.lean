import NR15.Ride.Base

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

open Locations
local notation "A" => t.array.matrix
local notation "U₀" => shadow t b K
local notation "S" => Snapshot.live (shadow t b K)
local notation "D" => Snapshot.dual (shadow t b K)
local notation "W₀" => markedCost t.charge (Snapshot.marks (shadow t b K))
variable {G : Locations t.rows (tree t b).1 (count (tree t b)+1)}
  {φ : Fin (count (tree t b)+1) → ℕ} {M : ℕ}

structure Sites (t : Stage F) (b : Port.Book F) (K : Selection t.pairs)
    (G : Locations t.rows (tree t b).1 (count (tree t b)+1))
    (φ : Fin (count (tree t b)+1) → ℕ) : Prop where
  well : Well t b K
  forest : ForSet t.rows (tree t b) (shadow t b K).live G
  choices : G.Maxima t.array.matrix (markedCost t.charge (shadow t b K).marks)
    (shadow t b K).dual K (shadow t b K).live φ

theorem Well.sites (w : Well t b K) (y : Idle t U₀) : ∃ G φ, Sites t b K G φ := by
  obtain ⟨G,g⟩ := w.layout y.pos
  obtain ⟨φ,l⟩ := all_endpoints g.fits w.prepared.coherent w.prepared.valid
    y.empty t.full g.reduced
  exact ⟨G,φ,w,g,l⟩

variable (r : Sites t b K G φ)
include r

theorem Sites.special : special t b = true ↔ (G.nodes S).special (S).card :=
  r.forest.special (masks (t:=t) (b:=b) (K:=K))

theorem Sites.valid : Feasible A (fun i => rates t b i.val) (readTree t.rows (tree t b)) K S := by
  erw [charged t b K]
  exact r.well.prepared.valid

theorem Sites.limits :
    G.Maxima A (fun i => rates t b i.val) (readTree t.rows (tree t b)) K S φ := by
  erw [charged t b K]
  exact r.choices

def land (b : Port.Book F) (x : Digit.Tail) : Port.Book F :=
  (b.1,x,b.2.2)

omit r in
theorem uniform {x : Digit.Tail} {u : Fin (count (tree t b)+1) → ℕ}
    (w : Well t b K)
    (g : ForSet t.rows (tree t b) S G)
    (l : G.Legal D (G.width S u))
    (p : Feasible A W₀ (G.move D (G.width S u)) K S)
    (y : (shadow t (land b x) K).dual = G.move D (G.width S u)) :
    Well t (land b x) K := by
  refine ⟨⟨?_,?_,?_,(vertices ..).ge⟩,?_⟩
  · change Feasible _ _ _ _ _
    rw [y];exact p
  · rw [y];exact preserve g.paths w.prepared.coherent l
  · rw [y];exact w.prepared.nested.moved _ _
  · rw [y]
    exact fun i hi j hj e => w.simple i (moved_live _ _ _ hi) j (moved_live _ _ _ hj) e


end NR15.Ride
