import NR15.Ages.Advance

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

/-- The hidden completion in W has already been exposed on precisely
the selected set H.  This does not require displaying it elsewhere. -/
structure Opened (t : Stage F) (f : ℕ) (V : t.Snapshot) (X Y : Selection t.pairs)
    (W : t.Snapshot) (H : Selection t.pairs) (c₁ : ℕ) : Prop where
  same : Same t V W
  ready : Prepared t.array.matrix t.charge W
  agree : Y ∩ H = W.chosen ∩ H
  count : Amount.Count (radius t) V.live.card f (candidates X Y V.marks).card
    (distance V.marks (observed W H).marks) c₁

theorem Opened.fresh (w : Opened t f V X Y W H c₁) (z : Idle t V) :
    Idle t (observed W H) :=
  ⟨(w.same.idle z).pos,Exhausted.observe (w.same.idle z).empty w.ready.valid (observe_align ..)⟩

theorem Opened.traced (w : Opened t f V X Y W H c₁)
    (q : Shift A t.charge (observed W H) U d j) :
    RideTo t V W U H d j ∧ U.live = V.live ∧
    Amount.Count R V.live.card f (candidates X Y V.marks).card (distance V.marks U.marks) c₁ ∧
    distance X Y + distance Y U.marks ≤ distance X V.marks + 2*#(candidates X Y V.marks) := by
  refine ⟨⟨w.same,w.ready.valid,q⟩,q.live.trans w.same.live.symm,?_,?_⟩
  · rw [← q.marks]; exact w.count
  have e := flips X Y V.marks H
  have b : align Y V.marks H = U.marks := by
    rw [w.same.marks,visible _ W.chosen _ _ w.agree]
    exact q.marks
  rw [b] at e
  exact (Nat.le_add_right ..).trans (le_of_eq e)

theorem Opened.moved (e : Age t n 1 i V V.marks)
    (w : Opened t f V X Y W H c₁) (g : cutoff R < V.live.card)
    (z : Tail.pending V ≤ 3*V.live.card) (q : Shift A t.charge (observed W H) U d j)
    (stop : U.vertices < V.vertices ∨ cap R V.live.card ≤ d) :
    Advance t n f V X U Y (distance X Y) (distance V.marks U.marks) c₁ := by
  obtain ⟨p,h,bnd,v⟩ := w.traced q
  exact advance e g (p.ride g z stop) (by rw [h];omega) (by rw [h]) bnd v

theorem Opened.again (e : Age t n 1 i V V.marks)
    (w : Opened t f V X Y W H c₁) (g : cutoff R < V.live.card) (hf : 1 ≤ f)
    (z : Tail.pending V ≤ 3*V.live.card) (q : Shift A t.charge (observed W H) U d j)
    (ready : Prepared A t.charge U) (win : Win t U Y b K)
    (s : (Port.view t b).live.card + 2 = U.live.card) :
    let Z := (Port.view t b).chosen
    Advance t n f V X (outgoing t b K) Z (distance X Y + distance Y Z)
      (distance V.marks U.marks + distance U.marks (Port.view t b).marks) c₁ ∧
      Well t (trim t b) K := by
  obtain ⟨p,h,bnd,v⟩ := w.traced q
  obtain ⟨a,o⟩ := p.take g z ready win
  rw [h] at s
  have r := completed win
  refine ⟨advance e g a s.ge (show (Port.view t b).live.card ≤ V.live.card by omega)
    (bnd.add hf _) ?_,o⟩
  change distance X Y + distance Y (Port.view t b).chosen +
    distance (Port.view t b).chosen (Port.view t b).marks ≤ _
  dsimp only at r
  omega


end NR15.Ages
