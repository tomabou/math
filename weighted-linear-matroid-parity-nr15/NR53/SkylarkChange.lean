import NR53.SkylarkOffset
import NR53.VergeUnion

/-! Ticking the old clock and then rebasing it implements the prices of the next mathematical cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}

variable {a₇ b₇ : PriceIndex}

include y in
theorem rezone_read (f : CountsFor w a₇) (g : CountsFor y b₇)
    (l : ListsAxes d A) (e : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (r : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) (p : PriceClock) (i : Fin n) :
    readQuote b₇ (rezone a₇ b₇ p d.1) i.val = readQuote a₇ p i.val := by
  rw [readQuote,rezone_group y f g l e r]
  simp only [rezone,overWrite_read]
  split
  · exact sub_add_cancel _ _
  next u =>
    have h : a₇.1.1 i.val = b₇.1.1 i.val := (f.1.key i).trans
      ((congrArg Fin.val (e i (mt (l.has i).mpr u))).trans (g.1.key i).symm)
    rw [← h];rfl

include y in
theorem Scanned.quoted (q : Scanned u s d₀ T t e j m l)
    (a : logFactor n ≤ c.β) (o : Log.Listed roots w.openingRoots)
    (f : CountsFor w a₇) (g : CountsFor y b₇)
    (b : ListsAxes d (allEdits w y (c.changesAt s roots)))
    {p : PriceClock} (v : Quoted x n a₇ p) :
    Quoted (hopBack x) n b₇ (rezone a₇ b₇ (tickClock p (elapsed x)) d.1) := by
  intro i
  exact (rezone_read y f g b (fun _ => edit_pins y)
    (fun _ => q.edit_active y a o) _ i).trans (v.advance f i)

end NR53.Front.Look.ScanEnv
