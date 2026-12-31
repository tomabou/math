import Rank2.Internal.Factors

/-! Appending one pending correction and updating a point vector. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Code Run

variable {m k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A B : Wire} {I : Type} {g : Gauge K} {h w h' w' : ℕ} {x : A K}

theorem Cost.write [Fintype I] [DecidableEq I] {P : Code A (Table I B)} {u : I → B K}
    {Q : Code A B} {v : B K} (hp : Cost g P x u w h) (hq : Cost g Q x v w' h') (i : I) :
    Cost g (.write P (.addr i) Q) x (Function.update u i v) (w+(w'+2)) (max h h') := by
  refine ⟨?_,?_⟩
  · simp only [Meets,Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,
      hp.run.1,hq.run.1,Nat.zero_max,Nat.max_zero,true_and]
    exact ⟨by have := hp.run.2.1; have := hq.run.2.1; omega,
      max_le_max hp.run.2.2 hq.run.2.2⟩
  · intro j
    change Low g (max h h') B (Function.update u i v j)
    by_cases e : j = i
    · rw [e,Function.update_self]; exact hq.low.mono (le_max_right _ _)
    · rw [Function.update_of_ne e]; exact (hp.low j).mono (le_max_left _ _)

namespace Book
variable {D : Book m k K} {F : Code A (Ledger m k)} {z : Code A Scalar} {t : K}

def append (F : Code A (Ledger m k)) (i : Fin k) (r : Fin m) (z : Code A Scalar) :
    Code A (Ledger m k) :=
  .pair (.seq F .fst) (.write (.seq F .snd) (.addr i) (makeFrame (read F) r z))

def appendW (m k : ℕ) := frameW m (readW k) + 2
def appendH (k h : ℕ) := factorH (readH k h)

theorem readH_ge (k h : ℕ) : h ≤ readH k h := by unfold readH; omega
theorem appendH_ge (k h : ℕ) : h ≤ appendH k h :=
  (readH_ge _ _).trans (le_max_left _ _)

theorem append_ok (hF : Cost g F x D.pack 0 h) (hz : Cost g z x t 0 h)
    (i : Fin k) (r : Fin m) :
    Cost g (append F i r z) x (D.record i r t).pack (appendW m k) (appendH k h) := by
  have hf := makeFrame_ok (read_ok hF) (hz.weaken le_rfl (readH_ge k h)) r
  rw [pack_record]
  exact (hF.left.pair (hF.right.write hf i)).weaken
    (by unfold appendW; omega) (max_le (appendH_ge _ _) (max_le (appendH_ge _ _) le_rfl))

theorem append_reset (hF : Cost g F x D.pack 0 (factorH h))
    (hM : Small g h D.flat) (ht : height g t ≤ h) (i : Fin k) (r : Fin m) :
    Low g (factorH h) (Ledger m k) (D.record i r t).pack :=
  low_record hF.low (factors_low hM ht r)

end Book
end Rank2.Internal
