import NR15.Ages.Take
import NR15.Ages.Savings
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

variable {l a c p c₁ : ℕ}

def outgoing (t : Stage F) (b : Port.Book F) (K : Selection t.pairs) :=
  shadow t (trim t b) K

/-- Number of physical flips, number of marks charged to the history,
and the final mismatch. -/
structure Advance (t : Stage F) (n f : ℕ) (V : t.Snapshot) (X : Selection t.pairs)
    (W : t.Snapshot) (Y : Selection t.pairs) (k l c₁ : ℕ) : Prop where
  history : Tick t V W l
  lost : V.live.card ≤ W.live.card + 2
  less : W.live.card ≤ V.live.card
  bill : V.live.card*k + stored t W Y ≤
    stored t V X + 2*((n+1)*f)*Amount.weighted (radius t) V.live.card l c₁

theorem advance (e : Age t n 1 i V V.marks) (g : cutoff R < V.live.card)
    (tick : Tick t V W l) (dec : V.live.card ≤ W.live.card+2) (h : W.live.card ≤ V.live.card)
    (bnd : Amount.Count R V.live.card f p l c₁)
    (cost : k+distance Y W.marks ≤ distance X V.marks + 2*p) :
    Advance t n f V X W Y k l c₁ :=
  ⟨tick,dec,h,Amount.pay (by omega) e.tiny bnd cost h⟩

theorem completed (w : Win t V X b K) :
    let Y := (Port.view t b).chosen
    let Z := (Port.view t b).marks
    distance X Y + distance Y Z ≤ distance X V.marks + 2 * distance V.marks Z := by
  have a := flips X (Port.view t b).chosen V.marks (changed X (Port.view t b).chosen)
  have eq : align (Port.view t b).chosen V.marks (changed X (Port.view t b).chosen) =
      (Port.view t b).marks := by
    rw [visible _ K _ _ w.agree]
    exact congrArg Snapshot.marks w.result.symm
  rw [seen,full_candidates,eq] at a
  exact (Nat.le_add_right ..).trans (le_of_eq a)

theorem finished (e : Age t n 1 i V V.marks)
    (g : cutoff R < V.live.card) (hf : 1 ≤ f) (z : Tail.pending V ≤ 3*V.live.card)
    (v : Prepared A t.charge V) (w : Win t V X b K)
    (s : (Port.view t b).live.card + 2 = V.live.card) :
    let Y := (Port.view t b).chosen
    Advance t n f V X (outgoing t b K) Y (distance X Y)
      (distance V.marks (Port.view t b).marks) 1 ∧ Well t (trim t b) K := by
  obtain ⟨a,y⟩ := direct w v g z
  exact ⟨advance e g a s.ge w.strict.le (Amount.Count.full _ _ _ hf) (completed w),y⟩


end NR15.Ages
