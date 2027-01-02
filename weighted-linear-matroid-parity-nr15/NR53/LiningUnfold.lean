import NR53.LiningMove
import NR53.LiningWidths

/-! Opening reveals exactly the indicated children, with the former price and the stored coefficient of each axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w

variable (a : w.opening (w.parts.ofAxis i))
include a

theorem unseal_data (e : j ∈ w.groupOf i) :
    (Pile.top (piles n x j)).2.1 = (w.peel.pin j).val ∧
    (Pile.top (piles n x j)).2.2.1 = w.peel.coeff j ∧
    piles n (hopBack x) j = lower (piles n x) j := by
  have y : piles n (hopBack x) j = w.peel.pile j := w.registered.pop j
  have d : w.parts.ofAxis j = w.parts.ofAxis i := e
  have l : w.guide.stage.level j ≠ 2 := by rw [w.group_level e,w.shortening i a];decide
  have b := ((w.peel.valid _).popped a).points
  have g : Pile.top (piles n x j) = Pile.top (w.stored j) := by simp only [Pile.top,w.cold_tail l]
  rw [g,Peel.pin,Peel.coeff,y,Peel.pile,d,ite_eq_left a]
  exact ⟨b.head _ e,b.coeff _ e,by simp only [lower,Pile.pop,w.cold_tail l,g]⟩

theorem unseal_part :
    childAt (piles n x) (w.groupOf i) (w.peel.pin i) = w.splitOf i := by
  ext j
  constructor
  · rintro ⟨e,d⟩
    exact Fin.ext ((w.unseal_data a e).1.symm.trans d)
  intro h
  have e := w.within_group h
  exact ⟨e,(w.unseal_data a e).1.trans (congrArg Fin.val h)⟩

theorem unseal_price (e : j ∈ w.groupOf i) :
    rewind (evalAt n x.1.1.1.2) (piles n x) (w.guide.stage.pin i) j = w.price j := by
  have b : (piles n x (w.guide.stage.pin i)).1 = elapsed x := a.2.2
  rw [rewind,b,w.cold_charge (w.shortening _ a) e]

theorem unseal_head :
    w.peel.pin i ∈ childAt (piles n x) (w.groupOf i) (w.peel.pin i) := by
  rw [w.unseal_part a]
  exact w.peel.fixed i

end NR53.Front.Look
