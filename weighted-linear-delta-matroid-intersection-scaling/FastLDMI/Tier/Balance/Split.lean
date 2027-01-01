import FastLDMI.Tier.Balance.Pick

/-! # Each side has its own representative and refines the parent owner -/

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


structure SplitAt (H : Sequence ξ s T) (d : Groups V)
    (p₀ : V → Option (Cut V)) (u d₂ : V → V) : Prop where
  correct : Correct H d
  chosen : Chosen T ξ.low.m d.key p₀
  up : Leads p₀ d.key false u
  down : Leads p₀ d.key true d₂

namespace SplitAt
variable (z : SplitAt H d₀ p₀ u d₂)
include z

theorem top (i : V) :
    d₀.key (u (d₀.key i)) = d₀.key i ∧ side p₀ d₀.key (u (d₀.key i)) = false := by
  apply z.up
  by_contra y
  have h : ∀ j, d₀.key j = d₀.key i → side p₀ d₀.key j := by
    intro j e
    cases a : side p₀ d₀.key j
    · exact (y ⟨j,e,a⟩).elim
    rfl
  obtain ⟨e,t,_⟩ := side_case (h i rfl)
  obtain ⟨b,_,w⟩ := (z.chosen.hit t).2
  have g : mass ξ.low.m d₀.key (d₀.key i) ≤
      weight ξ.low.m d₀.key (d₀.key i) e.tick.key e.head := by
    apply card_le_card
    intro j r
    have v := (in_pile.mp r).2
    exact mem_filter.mpr ⟨r,(at_cut (show p₀ (d₀.key j) = some e by rw [v,t])).mp (h j v)⟩
  omega

theorem lead (i : V) :
    d₀.key ((child p₀ u d₂ d₀).key i) = d₀.key i ∧
      side p₀ d₀.key ((child p₀ u d₂ d₀).key i) = side p₀ d₀.key i := by
  cases a : side p₀ d₀.key i with
  | false => simpa only [child,a,Bool.false_eq_true,if_false] using z.top i
  | true =>
    simp only [child,a,if_true]
    exact z.down _ ⟨i,rfl,a⟩

theorem partition (i j : V) :
    (child p₀ u d₂ d₀).key i = (child p₀ u d₂ d₀).key j ↔
    d₀.key i = d₀.key j ∧ side p₀ d₀.key i = side p₀ d₀.key j := by
  constructor
  · intro r
    exact ⟨(z.lead i).1.symm.trans ((congrArg d₀.key r).trans (z.lead j).1),
      (z.lead i).2.symm.trans ((congrArg (side p₀ d₀.key) r).trans (z.lead j).2)⟩
  rintro ⟨a,b⟩
  simp only [child,a,b]

theorem fixed (i : V) :
    (child p₀ u d₂ d₀).key ((child p₀ u d₂ d₀).key i) = (child p₀ u d₂ d₀).key i :=
  (z.partition _ _).mpr (z.lead i)

theorem clean : Clean ξ.mate (child p₀ u d₂ d₀).key := by
  refine ⟨fun i a => z.correct.clean.2 i a _ (z.lead i).1,?_⟩
  exact fun i a j r => z.correct.clean.2 i a j ((z.partition _ _).mp r).1

theorem uniform (e : (child p₀ u d₂ d₀).key i = (child p₀ u d₂ d₀).key j) :
    (child p₀ u d₂ d₀).tick i = (child p₀ u d₂ d₀).tick j := by
  obtain ⟨a,b⟩ := (z.partition _ _).mp e
  simp only [child,a,b,z.correct.uniform a]

end SplitAt
end
end FastLDMI.Tier.Balance
