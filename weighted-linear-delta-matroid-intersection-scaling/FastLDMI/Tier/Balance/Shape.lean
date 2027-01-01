import FastLDMI.Tier.Balance.Clock

/-! # Realizing a certified binary recursive call and its weight decrement -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


namespace SplitAt
variable (z : SplitAt H d₀ p₀ u d₂)
include z

theorem branch : RestorePrice.Branch ξ s (H.jobs d₀)
    (H.jobs (child p₀ u d₂ d₀)) (move p₀ u d₀.key) := by
  refine ⟨z.correct.sound,z.result.sound,fun _ a => active z.correct z.chosen a,
    z.partition,fun i _ => z.top i,?_,?_,?_⟩
  · intro i a
    simp only [Sequence.jobs,top_time (p₀:=p₀) (d₀:=d₀) (i:=i) a]
  · intro i _
    exact H.after _ _ (z.shorter i) (z.correct.valid i).early
  intro i j a b e r
  have t := z.earlier (i:=i) (j:=j) le_rfl e (Eq.symm r) a
  change side p₀ d₀.key j = false at b
  rw [b] at t;contradiction

theorem sub (i : V) : pile ξ.low.m (child p₀ u d₂ d₀).key ((child p₀ u d₂ d₀).key i)
    ⊆ pile ξ.low.m d₀.key (d₀.key i) := by
  intro j h
  have p := in_pile.mp h
  exact in_pile.mpr ⟨p.1,((z.partition j i).mp p.2).1⟩

theorem slice (r : p₀ (d₀.key i) = some c₀) (t : side p₀ d₀.key i) :
    pile ξ.low.m (child p₀ u d₂ d₀).key ((child p₀ u d₂ d₀).key i) =
      part ξ.low.m d₀.key (d₀.key i) c₀.tick.key c₀.head := by
  ext j
  rw [in_pile,z.partition,t,in_part]
  refine and_congr_right fun _ => and_congr_right fun a => ?_
  exact at_cut (by rw [a,r])

theorem outside (r : p₀ (d₀.key i) = some c₀) (t : side p₀ d₀.key i = false) :
    pile ξ.low.m (child p₀ u d₂ d₀).key ((child p₀ u d₂ d₀).key i) =
      pile ξ.low.m d₀.key (d₀.key i) \ part ξ.low.m d₀.key (d₀.key i) c₀.tick.key c₀.head := by
  ext j
  rw [in_pile,z.partition,t,mem_sdiff,in_pile,in_part]
  by_cases a : d₀.key j = d₀.key i
  · have b := at_cut (show p₀ (d₀.key j) = some c₀ by rw [a,r])
    rw [←Bool.not_eq_true,b]
    tauto
  simp [a]

theorem reduced (q : 1 < mass ξ.low.m d₀.key (d₀.key i)) :
    3*mass ξ.low.m (child p₀ u d₂ d₀).key ((child p₀ u d₂ d₀).key i) ≤
      2*mass ξ.low.m d₀.key (d₀.key i) := by
  cases r : p₀ (d₀.key i) with
  | none => exact (z.chosen.miss r (exists_good z.correct i q)).elim
  | some c =>
    obtain ⟨_,e,a⟩ := (z.chosen.hit r).2
    unfold weight at e a
    cases t : side p₀ d₀.key i
    · rw [mass,z.outside r t,part,card_sdiff_of_subset (filter_subset _ _)]
      unfold part at e a
      unfold mass at e a ⊢
      omega
    rw [mass,z.slice r t]
    exact a

end SplitAt
end
end FastLDMI.Tier.Balance
