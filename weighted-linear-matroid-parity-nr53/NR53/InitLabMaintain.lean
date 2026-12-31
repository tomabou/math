import NR53.InitLabLedger

/-! Both branches restore the clock and transcript invariants. The terminal operation does not assume the existence of a guide after the last event. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ}
open Reserve.Bundle
open Archive.Wide
variable {d₀ : Reserve.Shelf} {s₀ : Finset (Fin n)} {u₁ : Shears F}
  {c : Mem F} {prev : Mem Bool} {e : Event F}
open Phys.Reader.Collect Phys.Bands
variable {S cost N s d₁ : ℕ}
variable {q : Ledger F}

namespace Maintains

theorem start (f : CountsFor w A) (g : ∀ i : Fin n, c i.val = w.guide.coeff i) :
    Maintains w x 0 (beginLedger (n,(thin x).2,A,c)) :=
  ⟨initial_dates f,Recording.start f g⟩

variable (h : Maintains w old i q)
include h

theorem step (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (p : ListsAxes d₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i) (b : v.relabeled ⊆ s₀)
    (a : Log.Listed roots w.openingRoots) (y : roots.1 ≤ w.openingRoots.card) :
    Maintains v old (i+1) (moveLedger ((ledgerAt n i x old A q,A',u₁),roots,d₀.1)) :=
  ⟨h.dates.advance v f g p e l a y,h.history.step h.dates v f g s p e l b⟩

theorem skip (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (a : Unchanged x n) :
    Maintains v old (i+1) (skipLedger (ledgerAt n i x old A q,A',u₁)) :=
  ⟨h.dates.skip v a,h.history.skip h.dates v f g s a⟩

theorem finish (f : CountsFor w A) :
    let v := endLedger (ledgerAt n i x old A q)
    Archive.Wide.Realized v.1 old n (i+1) v.2 :=
  h.history.finish h.dates f

end Maintains

theorem begin_size (v : FirstTouch F) :
    tapeSize 0 (beginLedger v).2 = v.1+1 := first_size v

theorem edit_size (v : LedgerUpdate F) :
    tapeSize (v.1.1.1.2.1+1) (moveLedger v).2 ≤
      tapeSize v.1.1.1.2.1 v.1.1.2.2.2.2.2 + editUnits v := by
  refine (add_size (ledgerHeader v.1.1) (touchArgs v.1 v.2.2).2).trans
    (Nat.add_le_add_left ?_ _)
  change 3*v.2.2.1+v.1.2.2.2.1.1+1 ≤ editUnits v
  unfold editUnits
  omega

theorem skip_size (v : LedgerNext F) :
    tapeSize (v.1.1.2.1+1) (skipLedger v).2 ≤
      tapeSize v.1.1.2.1 v.1.2.2.2.2.2 + quietUnits v :=
  (add_size (ledgerHeader v.1) (touchArgs v Reserve.blank.1).2).trans
    (Nat.add_le_add_left (by simp [cardWork,touchArgs,Reserve.blank,quietUnits]) _)

theorem finish_size (v : LedgerIn F) :
    recordCost (endLedger v).1 (v.1.2.1+1) = tapeSize v.1.2.1 v.2.2.2.2.2 :=
  end_size (ledgerHeader v) (lastArgs v).2

end NR53.Front.Look.ScanEnv.Initial
