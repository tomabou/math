import Rank2.OnlineFast.Tree
import Rank2.Fast.Newton

/-! Fixed length Newton iteration, with one round per halving of the
requested precision. Neither log nor exponentiation is an instruction. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {k d n t w : ℕ} {P : ℕ[X]}

noncomputable def invertSeries (f : Conv d n) : (m : ℕ) → Dyad m → InvProc d n :=
  bisect (R:=fun _ _ => InvProc d n) (fun _ => seed d n)
    (fun _ _ ih => deepen f (ih ()))

theorem series_ok {f : Conv d n} (hf : Multiplies f w P) (ht : 2^t ≤ n)
    {m : ℕ} (hm : Dyad m) (he : 2^t=m) :
    Approximates (invertSeries f m hm) w t P := by
  induction t generalizing m with
  | zero =>
    rw [pow_zero] at he
    subst m
    rw [invertSeries,bisect_one]
    exact seed_ok d n w P
  | succ t ih =>
    have hr := ih ((Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans ht)
      (show Dyad (2^t) from ⟨t,rfl⟩) rfl
    rw [pow_succ'] at he
    subst m
    rw [invertSeries,bisect_two _ _ (show Dyad (2^t) from ⟨t,rfl⟩)]
    exact deepen_ok hf hr ht

@[macro_inline] def improveEC {q : InvProc d n} (hk : 2 ≤ k) (hn : 0 < n)
    (x : EC q 512 8) : EC (deepen (multiply k d n) q) 512 7 := by
  unfold deepen
  apply EC.keepWork (d:=160) (a:=8) (b:=256) x
  · emit_ec [convRun hk]
  · apply AtLeast.weaken (AtLeast.seq (AtLeast.none _)
      (AtLeast.keep (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)) (AtLeast.none _)))
    rw [Fintype.card_fin]
    omega
  · decide
  · decide

def seriesEC (k d n : ℕ) (hk : 2 ≤ k) (hn : 0 < n) :
    ∀ m hm, EC (invertSeries (multiply k d n) m hm) 512 8 :=
  bisect (R:=fun m hm => EC (invertSeries (multiply k d n) m hm) 512 8)
    (fun _ => by
      rw [invertSeries,bisect_one]
      exact (show EC (seed d n) 512 7 by emit_ec).control)
    (fun i hi ih => (improveEC hk hn (ih ())).control.adjust (by
      unfold invertSeries; rw [bisect_two _ _ hi]))

end Rank2.OnlineFast
