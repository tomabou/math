import NR53.LookRank

/-! Running the local clock repeatedly costs only an additive
quadratic height increase per launch. -/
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

theorem carry (v : Look w.peel.hubs (hopBack x) w.peel.parts) (i) :
    (piles n (hopBack (hopBack x)) i).2.1 + w.rankAt i ≤
      (piles n (hopBack x) i).2.1 + v.rankAt i := by
  by_cases h : w.guide.stage.level i = 2
  · obtain ⟨a,b⟩ := w.monotone v i h
    obtain ⟨y,z⟩ := v.charge i
    rcases a.eq_or_lt with e|e
    · have u := b e
      by_contra l
      exact (z (by omega)).2 u
    · omega
  · have u := v.first_bound i
    have e : w.rankAt i = 0 := ite_eq_right h
    omega

theorem bounded (i) : w.rankAt i ≤ (n+1)*n+n := by
  simpa only [Fintype.card_fin,rankAt] using (Stages.Stage.rise_le
    (a := w.guide.stage) (i := i) (p := w.price))

end Look

theorem Walk.bound_after {x' : Cabinet F} (m : Walk R x P x') (i : Fin n) (k : ℕ)
    (init : (piles n x i).2.1 ≤ k+((n+1)*n+n))
    (enter : ∀ w : Look R x P, (piles n (hopBack x) i).2.1 ≤ k+w.rankAt i) :
    (piles n x' i).2.1 ≤ k+((n+1)*n+n) := by
  induction m with
  | stop => exact init
  | step w _ ih =>
    have h := enter w
    refine ih (h.trans (Nat.add_le_add_left (w.bounded i) k)) ?_
    intro v
    have a := w.carry v i
    omega

theorem Walk.height {x' : Cabinet F} (m : Walk R x P x') (i : Fin n) :
    (piles n x' i).2.1 ≤ (piles n x i).2.1 + ((n+1)*n+n) :=
  m.bound_after i _ (Nat.le_add_right _ _) (fun w => w.first_bound i)

end NR53.Front
