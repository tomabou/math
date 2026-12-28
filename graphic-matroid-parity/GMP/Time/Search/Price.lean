import GMP.Time.Search.Engine

/-!
# The prefix budget implies both outer search budgets

The initialization, final projection and amortized reserve each have
an allowed setup charge. The daily allowance pays for the number of
days reached; in particular a success at short distance incurs the
shorter charge even in a terminal run.
-/

namespace GMP.Search.Calls

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input Names Routes
open GMP.Outer GMP.Driver GMP.Time

namespace Engine

variable {Q X Y : Type} {E : Engine Q X Y}
  {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {C : ℝ}

structure Starts (E : Engine Q X Y) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (C : ℝ) where
  sim : (E.visits.lift (Names.decode n m)).Realization
    (machine G.matrix s) (valid G.matrix s)
  credit : Q → ℕ
  daily : ℕ
  paid : Rounds.Prices sim credit daily
  ready : sim.before 0 (E.init.run (board G s)).1
  start : sim.view (E.init.run (board G s)).1 = initial G.matrix s
  release : Release E G s sim C
  init_cost : ((E.init.run (board G s)).2 : ℝ) + credit (E.init.run (board G s)).1 ≤
    C * m * W n
  daily_cost : (daily : ℝ) ≤ C * scale n (1/4)

private theorem price_aux {base cur out reserve a r cost : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 ≤ C)
    (init : (base : ℝ) + reserve ≤ C * m * W n) (release : (out : ℝ) ≤ C * m * W n)
    (daily : (a : ℝ) ≤ C * scale n (1/4)) (step : cur ≤ reserve + 1 + r*(4*a+27))
    (endCost : cost ≤ base + cur + out + 55) :
    (cost : ℝ) ≤ (4*C+83) * search n m r := by
  have one := one_search hn hm r
  have S := scale_ge_one hn (show 0 ≤ (1:ℝ)/4 by norm_num)
  have w := W_nonneg n
  have price := Nat.cast_le (α := ℝ) |>.mpr endCost
  have run := Nat.cast_le (α := ℝ) |>.mpr step
  push_cast at price run
  have day := mul_le_mul_of_nonneg_left daily (Nat.cast_nonneg r)
  have extra : (r : ℝ) ≤ search n m r := by
    have nonneg := scale_nonneg n (1/4)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) S).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg m) w)))
  have a₁ : 0 ≤ C*m*W n := by positivity
  have a₂ : 0 ≤ C*scale n (1/4) := mul_nonneg hc (scale_nonneg _ _)
  unfold search at *
  linarith only [init,release,price,run,day,one,extra,a₁,a₂]

theorem Starts.result (h : Starts E G s C) (hn : 0 < n) (hm : 0 < m)
    (hc : 0 ≤ C) (hs : Independent G.matrix s) (k : ℕ) :
    let z := E.service.run (k,board G s)
    Agrees G s k z.1 ∧ (z.2 : ℝ) ≤ (4*C+83) * search n m (elapsed k z.1.2.2) := by
  let b := E.init.run (board G s)
  let u := E.visits.run (k,dimensions G.matrix s,b.1)
  obtain ⟨val,fee⟩ := E.run_spec G s k
  obtain ⟨same,work⟩ := measured_span E.legal h.paid hs h.ready h.start k
  have live : h.sim.InPhase u.1.1 := output_live k h.ready h.start
  have last := (h.release.ok _ live).2.2
  dsimp only
  rw [val]
  refine ⟨h.release.agrees live same,?_⟩
  exact price_aux hn hm hc h.init_cost last h.daily_cost work fee

theorem solves (hn : 0 < n) (hm : 0 < m) (hnm : n ≤ 4*m) (hc : 0 ≤ C)
    (all : ∀ s, Independent G.matrix s → Nonempty (Starts E G s C)) :
    Solves E.service G (4*C+83) where
  nonnegative := by positivity
  vertices := hn
  labels := hm
  reduced := hnm
  run s hs k _ := by
    obtain ⟨h⟩ := all s hs
    exact h.result hn hm hc hs k

end Engine
end GMP.Search.Calls

