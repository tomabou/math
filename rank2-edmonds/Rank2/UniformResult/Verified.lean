import Rank2.UniformResult.Runner

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.UniformResult
open UniformMM (Config)
open Polynomial OnlineExtension
open UniformDense (pass Same Post)
open Synth (Answers)
variable {n p m b C w d : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {B : Config} {A D E s ε : ℝ} {full : Bool} {P Q : ℕ[X]} {u : Engine}
    {a : Data n p m K}
attribute [local irreducible] Pencil.rank

/-- A single absolute constant pays for the compression at exponent s,
with the same elimination configuration as the right-to-left basis. -/
theorem setup (hε : 0 < ε) :
    ∃ B C D, Resize.Valid B C D (panel C D (9/4+ε)) (9/4+ε) := by
  let t := 9/4+ε
  have ht : 2 < t := by unfold t;linarith
  obtain ⟨B,C,_,hb⟩ := UniformMM.square hε
  obtain ⟨D,hD,he⟩ := UniformElim.of_square ht hb
  refine ⟨B,C,D,ht,hD,by unfold panel;positivity,hb,he,?_⟩
  intro n p m K _ _ g b a ha
  have hp : UniformPre.Ready B C D t (UniformPre.span n p m) :=
    ⟨by unfold UniformPre.span;omega,hb,he⟩
  have h := hp.run_ok ha
  exact ⟨h.val.1,(Nat.cast_le.mpr h.work).trans (UniformPre.scaled ht.le hD C n p m),
    h.peak,h.val.2⟩

variable (hv : Resize.Valid B C D (panel C D s) s)
include hv

theorem answer (hu : Controls u full P (RightBasis.size n p m) w)
    (g : Gauge K) (a : Data n p m K) :
    Answers full a (online B u full K (height g) a)
      (w+Resize.fee D (panel C D s) s n p m) := by
  let q : RightBasis.Runner n p K := fun _d x => solve B u full (height g) x
  obtain ⟨_,ha⟩ := Resize.bounded g a
  apply RightBasis.lift_cost (RightBasis.run_ok hv.square hv.pivots hv.pos hv.two.le ha q
    (w:=⌊panel C D s*(extent n p (RightBasis.size n p m):ℝ)^s⌋₊+w+20) ?_)
  · unfold Resize.fee
    omega
  intro x
  obtain ⟨_,hx⟩ := Resize.bounded g x
  exact (solve_ok hv.square hv.pivots hv.two.le hv.pos hu hx).1

theorem height_bound (P : ℕ[X]) :
    ∃ R : ℕ[X], ∀ n p m w, ∀ {u : Engine} {full : Bool},
      Controls u full P (RightBasis.size n p m) w →
      ∀ a : Data n p m ℚ, (online B u full ℚ bits a).peak ≤ R.eval (inputLength a) := by
  obtain ⟨L,hL⟩ := UniformPre.peak_polynomial C
  obtain ⟨T,hT⟩ := RightBasis.peak_polynomial C
  refine ⟨RightBasis.outer T (L + P.comp (X+L)),?_⟩
  intro n p m w u full hu a
  apply RightBasis.run_bits hv.square hv.pivots hv.two.le a (fun _d x => solve B u full bits x)
    (hT n p m a)
  intro x
  have h := (solve_ok hv.square hv.pivots hv.two.le hv.pos hu (input_small x)).2
  have ht : RightBasis.size n p m ≤ inputLength x := by
    have ha := entries_card (Pencil.base x)
    rw [Fintype.card_fin,Fintype.card_fin] at ha
    exact (min_le_right ..).trans (ha.trans (by unfold inputLength;omega))
  rw [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
  exact h.trans (Nat.add_le_add (hL _ _ _ x) (Precision.eval_le P (Nat.add_le_add ht (hL _ _ _ x))))

theorem verify (hu : Works u ε A P) (hA : 0 < A) (he : s = 9/4+ε) (full : Bool) :
    Resize.Verified (online B u full) full
      (fun n p m => (A + Resize.factor D (panel C D s) s) * Resize.fastTime ε full n p m) := by
  obtain ⟨R,hR⟩ := height_bound hv P
  refine ⟨R,fun n p m => ?_⟩
  obtain ⟨w,hw,h⟩ := controls hu full (RightBasis.size n p m)
  let f := online B u full
  have ha (L : Type) [Field L] [DecidableEq L] (g : Gauge L) (x : Data n p m L) :
      Answers full x (f L (height g) x) (w+Resize.fee D (panel C D s) s n p m) :=
    answer hv h g x
  have hr (a : Data n p m ℚ) : (f ℚ bits a).peak ≤ R.eval (inputLength a) :=
    hR n p m w h a
  refine ⟨_,?_,ha,?_,hr,?_⟩
  · dsimp only [Resize.fastTime]
    rw [Nat.cast_add,← he]
    exact (add_le_add hw (hv.fee_le n p m)).trans
      (Resize.combined hA.le hv.factor_pos.le (by unfold Resize.power;positivity)
        (Resize.front_nonneg ..))
  · exact fun L _ _ g _ hp => UniformDense.fromBuffers_ok (h:=height g) hp (ha L g)
  · exact fun _ hp => UniformDense.fromBuffers_peak hp hr

end Rank2.UniformResult
