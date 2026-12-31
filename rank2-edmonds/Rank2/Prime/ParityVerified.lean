import Rank2.Prime.ParityBudget
import Rank2.Forest.PrimalSpeed

/-! Deterministic subcubic recovery in the homogeneous alternating case.
The output mask selects independent pairs of optimum cardinality, and its
indicator realizes the maximum rank on the named principal minor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Polynomial Primal

variable {n m : ℕ} {ε : ℝ}

theorem append_speed (hε : 0 < ε) : Quick.PostSpeed Parity.law ε := by
  obtain ⟨D,P,hD,h⟩ := budget (by linarith) (MM.square hε)
  refine ⟨D,P,hD,fun n p m _ _ => ?_⟩
  by_cases e : p = n
  · subst p
    obtain ⟨q,v,hq,hv⟩ := h n m
    exact ⟨q,v,hq,hv.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) hD.le)⟩
  · refine ⟨.snd,0,?_,by simp;positivity⟩
    intro K _ _ g b a y x _ _ hq
    exact ⟨y,x,⟨rfl,le_rfl,Nat.zero_le _⟩,hq.1.1,fun h => (e h).elim⟩

theorem law_speed (hε : 0 < ε) : Parity.law.Speed (599/200) ε :=
  Quick.postprocess hε empty (append_speed (half_pos hε))

abbrev Solver (n m : ℕ) := Code (Data n n m) (Record n n m)

def Gives (q : Solver n m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n n m K),
    let h := q.run (fun _ => 0) a
    Completed a h.val ∧ h.work ≤ w) ∧
  (∀ a : Data n n m ℚ,
    let h := q.run bits a
    Completed a h.val ∧ h.work ≤ w ∧ h.peak ≤ P.eval (inputLength a))

def Speed (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ n m : ℕ,
    ∃ (q : Solver n m) (w : ℕ), Gives q w P ∧
      (w:ℝ) ≤ D*((extent n n m:ℝ)^(9/4+ε) + (width m:ℝ)^(599/200+ε))

theorem speed (hε : 0 < ε) : Speed ε := by
  obtain ⟨D,P,hD,h⟩ := law_speed hε
  refine ⟨D,P,hD,fun n m => ?_⟩
  obtain ⟨k,_,q,w,hq,hw⟩ := h n n m
  refine ⟨q.seq .fst,w,⟨?_,?_⟩,hw⟩
  · intro K _ _ a
    have hq' := hq.1 K a
    exact ⟨hq'.1.1,by simpa [Code.run,Run.pure] using hq'.2⟩
  · intro a
    have hq' := hq.2 a
    exact ⟨hq'.1.1,by simpa [Code.run,Run.pure] using hq'.2⟩

end Rank2.Parity

