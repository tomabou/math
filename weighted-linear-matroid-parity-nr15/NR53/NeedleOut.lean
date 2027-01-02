import NR53.NeedleStock
import NR53.LiningUnfold

/-! Opening a branch consumes the coefficients stored by previous shears, including the last event of a movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing

def ejected := univ.filter fun i => w.peel.coeff i ≠ 0

theorem stock_raise (i : Fin n) :
    Pile.inked (w.stored i) = Pile.inked (piles n x i) + Pile.ink (w.guide.coeff i) := by
  by_cases l : w.guide.stage.level i = 2
  · rw [stored,Save.record]
    split
    next g =>
      have z := (g.2 i rfl).2
      simp [z,Pile.ink]
      rfl
    rw [Save.update,ite_eq_left l,Pile.inked_push]
  have z : w.guide.coeff i = 0 := by
    by_contra a
    exact l (w.coupled i a).1
  simp [Pile.ink,z,Pile.inked,w.cold_tail l]

theorem stock_lower (i : Fin n) :
    Pile.inked (piles n (hopBack x) i) + Pile.ink (w.peel.coeff i) =
      Pile.inked (w.stored i) := by
  have y : piles n (hopBack x) i = w.peel.pile i := w.registered.pop i
  rw [y,Peel.pile]
  split
  next g =>
    have h := ((w.peel.valid _).popped g).points
    have k : (Pile.top (w.stored i)).2.2.1 = w.peel.coeff i := h.coeff i rfl
    rw [← k]
    exact Pile.inked_pop (h.exists_at i rfl)
  next g =>
    have u : w.peel.coeff i = 0 := by
      rw [← w.registered.scale,scaleBack,ite_eq_right (mt (w.flags i).mp g)]
    simp [u,Pile.ink]

def inkCount (n : ℕ) (x : Cabinet F) := ∑ i, Pile.inked (piles n x i)

theorem stock_balance :
    inkCount n (hopBack x) + w.ejected.card = inkCount n x + w.injected.card := by
  rw [inkCount,inkCount,ejected,injected,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (w.stock_lower i).trans (w.stock_raise i)

end Look
end NR53.Front
