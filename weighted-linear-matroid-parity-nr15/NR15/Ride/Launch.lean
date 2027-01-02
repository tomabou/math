import NR15.Ride.Pass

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

open NR53.Branched.Events Graph Matrix Skew Skew.Hubs Wedge Front Phys Phys.Uncut
variable {key : Depot F} {L E : Type} [Fintype L] [Fintype E]
  {D₁ : Family F (Fin n) L} {R : Hubs D₁ E} {P : E → FamilyOut F (Fin n)}
  {e : Reprice.Task (Ordinary.Name t.pairs S₀) n} {s : (shadow t b K).live ⊆ S₀}

def job (t : Stage F) (b : Port.Book F) (key : Depot F) :=
  Stroke.job t.rows t.pairs (rates t b) (tree t b) b.1.2 key

set_option maxHeartbeats 2400000 in
theorem mounted_pass (v : Sites t b K G φ) (o : special t b = false)
    (h : Stroke.Briefing (r:=t.rows) (p:=t.pairs) A K (tree t b) G φ
      (rates t b) b.1.2 e s key R P M) :
    Pass t b K G φ M (Decision.chosen (job t b key) M) (Stroke.proposal (job t b key) M).1.2.2 := by
  refine ⟨v,o,h.stop,h.target,?_⟩
  intro i hi
  have a := h.added ⟨i,hi⟩
  change (D).price i - (Stroke.uplift S (Stroke.plan (job t b key) M).2.1 ⟨i,hi⟩ : ℤ) =
    (shadow t (land b (Stroke.proposal (job t b key) M).1.2.2) K).dual.price i -
      (Decision.chosen (job t b key) M : ℤ) at a
  omega


end NR15.Ride
