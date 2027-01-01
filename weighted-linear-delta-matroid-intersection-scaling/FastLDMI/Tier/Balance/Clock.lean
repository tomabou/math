import FastLDMI.Tier.Balance.Split

/-! # Cut times only decrease and an earlier active fiber cannot be split -/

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


theorem top_time (a : side p₀ d₀.key i = false) :
    (child p₀ u d₂ d₀).tick i = d₀.tick i := by
  simp only [child,a,Bool.false_eq_true,if_false]

theorem split_time (a : side p₀ d₀.key i) (r : p₀ (d₀.key i) = some c₀) :
    (child p₀ u d₂ d₀).tick i = c₀.tick := by
  simp only [child,a,if_true,r]

namespace SplitAt
variable (z : SplitAt H d₀ p₀ u d₂)
include z

theorem valid (i : V) : H.valid ((child p₀ u d₂ d₀).tick i) := by
  cases a : side p₀ d₀.key i with
  | false => rw [top_time a];exact z.correct.valid i
  | true =>
    obtain ⟨e,t,_⟩ := side_case a
    rw [split_time a t]
    exact H.choices e (z.chosen.hit t).1

theorem shorter (i : V) :
    ((child p₀ u d₂ d₀).tick i).index ≤ (d₀.tick i).index := by
  cases a : side p₀ d₀.key i with
  | false => rw [top_time a]
  | true =>
    obtain ⟨e,t,w⟩ := side_case a
    rw [split_time a t]
    exact early z.correct z.chosen t w

theorem localize (e : (child p₀ u d₂ d₀).key i = (child p₀ u d₂ d₀).key j) :
    ((child p₀ u d₂ d₀).tick i).key i = ((child p₀ u d₂ d₀).tick i).key j := by
  obtain ⟨a,b⟩ := (z.partition _ _).mp e
  cases y : side p₀ d₀.key i with
  | false => rw [top_time y]; exact z.correct.localize a
  | true =>
    obtain ⟨c,t,w⟩ := side_case y
    rw [split_time y t]
    have r := (at_cut (show p₀ (d₀.key j) = some c by rw [←a,t])).mp (b.symm.trans y)
    exact w.trans r.symm

theorem earlier (a : n ≤ ((child p₀ u d₂ d₀).tick i).index)
    (g : d₀.key i = d₀.key j) (f : (H.state n).m i = (H.state n).m j)
    (v : side p₀ d₀.key i) : side p₀ d₀.key j := by
  obtain ⟨e,t,r⟩ := side_case v
  rw [split_time v t] at a
  have h := H.choices e (z.chosen.hit t).1
  apply (at_cut (show p₀ (d₀.key j) = some e by rw [←g,t])).mpr
  have q : e.tick.key i = e.tick.key j := by rw [h.labels];exact H.later a h.early f
  exact q.symm.trans r

theorem result : Correct H (child p₀ u d₂ d₀) := by
  refine ⟨z.clean,?_,?_,z.fixed,fun _ _ e => z.uniform e,z.valid,fun _ _ e => z.localize e,?_⟩
  · intro i j e
    exact (z.partition _ _).mpr ⟨z.correct.first e,same_side z.correct z.chosen e⟩
  · exact fun _ _ e => z.correct.last ((z.partition _ _).mp e).1
  intro i j t a b e
  have g := z.correct.together (a.trans (z.shorter _)) (b.trans (z.shorter _)) e
  exact (z.partition _ _).mpr ⟨g,Bool.eq_iff_iff.mpr
    ⟨z.earlier a g e,z.earlier b g.symm e.symm⟩⟩

end SplitAt
end
end FastLDMI.Tier.Balance
