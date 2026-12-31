import NR53.RiseRank
import NR53.StackWalk

/-! One inspection changes the stack height on an axis by at
most one, and a new frame consumes a unit of the rank bound. -/
set_option autoImplicit false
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
include w

open Stages

def rankAt (i : Fin n) := w.guide.stage.rise w.price i

theorem closed (i) (y : w.guide.stage.level i = 2) :
    ¬ w.opening (w.parts.ofAxis i) :=
  fun q => by have := w.shortening i q;omega

theorem stays : Stage.Stays w.guide.stage w.reveals.children := by
  intro i h
  have y := w.closed i h
  exact ⟨w.reveals.keep i y,(ite_eq_right y).trans h⟩

theorem charge (i : Fin n) :
    (piles n (hopBack x) i).2.1 ≤ (piles n x i).2.1 + 1 ∧
    ((piles n x i).2.1 < (piles n (hopBack x) i).2.1 →
      w.guide.stage.level i = 2 ∧ ¬Save.Fused w.guide (w.guide.toHead i)) := by
  rw [show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i,Peel.pile]
  by_cases u : w.guide.stage.level i = 2
  · rw [ite_eq_right (w.closed i u),stored,Save.record]
    split
    · simp [Pile.resize]
    next a =>
      rw [Save.update,ite_eq_left u]
      exact ⟨le_rfl,fun _ => ⟨u,a⟩⟩
  · split <;> simp [Pile.pop,w.depth i u]
    omega

theorem first_bound (i : Fin n) :
    (piles n (hopBack x) i).2.1 ≤ (piles n x i).2.1 + w.rankAt i := by
  obtain ⟨a,h⟩ := w.charge i
  by_cases m : (piles n x i).2.1 < (piles n (hopBack x) i).2.1
  · exact a.trans (Nat.add_le_add_left (Stage.rise_pos (p := w.price) (h m).1) _)
  · omega

theorem shear_tie (j) (m : w.guide.coeff j ≠ 0) :
    evalAt n x.1.1.1.2 (w.guide.stage.pin j) = evalAt n x.1.1.1.2 j :=
  (Save.homogeneous w.guide D.form w.state.root.priced w.state.root.one_color j m).1

variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include v

theorem monotone (i) (m : w.guide.stage.level i = 2) :
    w.rankAt i ≤ v.rankAt i ∧
      (w.rankAt i = v.rankAt i → Save.Fused v.guide (v.guide.toHead i)) := by
  have r : w.price = evalAt n (hopBack x).1.1.1.2 := w.priced.symm
  have y := Stage.rise_progress (p := w.price) (q := v.price) w.stays
    (w.arrives.joins v.prefer) (fun j u z => by
      rw [r]
      exact v.guide.decrease v.pos u z) m (w.grows v i m)
  refine ⟨y.1,fun e => ⟨(v.guide.stage.common i).trans (w.grows v i m),?_⟩⟩
  intro j h
  have a : v.guide.stage.pin j = v.guide.stage.pin i := congrArg Subtype.val h
  obtain ⟨b,c⟩ := y.2 e j (v.guide.stage.member.mpr a)
  refine ⟨b,?_⟩
  by_cases d : v.guide.stage.pin j = j
  · simpa only [d] using v.guide.center j
  · by_contra z
    apply c d
    rw [r]; exact v.shear_tie _ z

end Look
end NR53.Front
