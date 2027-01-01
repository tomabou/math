import FastLDMI.Audit.Mass.Fiber

/-! # The balance inequality holds for every tree admitted by the overlay cache. -/

open Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 2600

variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Book V K} {C : V → Prop} {h : V} {q r : V → ℤ}
    {Y : Bin V K} {L M : Polar.Change V K} {x : Store V K}
    {l : ℤ} {f : V → K} {b : Disk V K} {v : Twig V K}


theorem push (g : Balanced P C r) (z : Tier.Stem P C h q M l f r)
    (a : ∀ i, C i → C (P.mate i)) : Balanced P C q := by
  intro U _ _ e s
  obtain ⟨j,b⟩ := s.fill _ z.center
  obtain ⟨k,c⟩ := s.fill _ (a _ z.center)
  have nj : j ≠ k := fun eq => z.ordinary h z.center (by rw [← c,← eq,b])
  have card : 2 ≤ Fintype.card U := by
    simpa only [card_pair nj] using card_le_univ ({j,k} : Finset U)
  have v : 0 ≤ Polar.shift U l :=
    mul_nonneg (by omega) z.positive.le
  have w : (∑ i, q (e i)) = (∑ i, r (e i)) - Polar.shift U l := by
    change ∑ i, (q ∘ e) i = _
    rw [z.prices.view s b,sum_grow]
    rfl
  have d := g s
  simp only [excess,fun i => z.ordinary _ (s.mem i), ↓reduceIte,sum_sub_distrib,
    sum_add_distrib] at d ⊢
  omega

theorem carried {N : Polar.Change V K} (z : Sealed P Q Y C h q M l f b L N)
    (u : Cache Q (Y.under h) C b.low N)
    (g : Balanced Q C b.low.q) : Balanced P C b.base := by
  intro U _ _ e s
  have a : Tier.Rewrite.Fair C P b.base Q b.low.q := Tier.Rewrite.fair_file (z.file u)
  have j := a s
  have nq (i : U) : Q.mate (e i) ≠ e i := by
    rw [← z.held.mate _ (s.mem i)]
    exact z.ordinary _ (s.mem i)
  have d := g s
  simp only [excess,fun i => z.ordinary _ (s.mem i),nq, ↓reduceIte,
    fun i => z.held.payment _ (s.mem i),sum_sub_distrib] at d ⊢
  simp only [Tier.Rewrite.tally] at j
  rw [j]
  exact d

theorem stored (t : Stored P Y C h q M v) : Balanced P C q := by
  induction t with
  | point a c => exact point a c
  | pair a c => exact pair a c
  | fork z _ ih =>
    exact push (combine _ ih) z.toStem z.face.mate
  | held z k ih =>
    exact push (carried z ⟨z.old.low,k⟩ (combine _ ih)) z.toStem z.face.mate

theorem all (u : Cache P Y C x M) : Balanced P C x.q :=
  combine x.m fun i t => stored (u.stored i t)


end
end FastLDMI.Audit.Mass
