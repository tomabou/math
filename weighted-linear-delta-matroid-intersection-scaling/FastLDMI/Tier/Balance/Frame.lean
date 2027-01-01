import FastLDMI.Tier.Balance.Sequence

/-! # Shared old row keys imply a shared active owner -/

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


def Groups.words (d : Groups V) : Target.Words V :=
  ⟨fun i => (d.tick i).rows, fun i => (d.tick i).price⟩

namespace Correct
variable (u : Correct H d₀)
include u

theorem sound : Sound ξ s (H.jobs d₀) := by
  refine ⟨u.clean,u.first,u.last,?_,?_,?_,?_⟩
  · intro i j e
    unfold Sequence.jobs; simp only [u.uniform (show d₀.key i = d₀.key j from e)]
  · intro i j e
    have y := u.localize e
    rw [(u.valid i).labels] at y
    exact y
  · exact fun i => H.paths _ (u.valid i).early
  exact fun i => H.drift _ (u.valid i).early

theorem home (i : V) : d₀.tick (d₀.key i) = d₀.tick i := u.uniform (u.idempotent i)

theorem same_axis {i' j' : V} (a : ξ.mate j ≠ j) (b : ξ.mate j' ≠ j')
    (e : (d₀.tick i).rows j = (d₀.tick i').rows j') : j = j' := by
  have r := congrArg H.axis e
  rwa [(u.valid i).owned _ a,(u.valid i').owned _ b] at r

theorem same_group {i' : V} (a : ξ.mate j ≠ j) (b : ξ.mate i' ≠ i')
    (c : (H.state (d₀.tick i).index).A j i ≠ 0)
    (d : (H.state (d₀.tick i').index).A j i' ≠ 0)
    (e : (d₀.tick i).rows j = (d₀.tick i').rows j)
    (f : (d₀.tick i).index ≤ (d₀.tick i').index) : d₀.key i = d₀.key i' := by
  rw [← (u.valid i').rows _ a _ b,←e,(u.valid i).rows _ a _ b] at d
  have p := WeakPrice.Track.aligned (H.paths _ (u.valid i).early)
  exact u.together le_rfl f ((p c).symm.trans (p d))

theorem frame : Target.Frame ξ (H.jobs d₀) d₀.words := by
  refine ⟨?_,?_,?_⟩
  · intro i j a b
    simp only [Groups.words,Sequence.jobs,u.home]
    exact (u.valid i).rows _ b _ a
  · intro i j a b
    simp only [Groups.words,Sequence.jobs,u.home,(u.valid i).prices]
  intro h j h' j' x y e
  obtain ⟨a,i,rfl,b,c⟩ := x
  obtain ⟨a',i',rfl,b',c'⟩ := y
  simp only [Groups.words,Sequence.jobs,u.home] at e
  have p := u.same_axis a a' e
  subst j'
  refine ⟨?_,rfl⟩
  rcases le_total (d₀.tick i).index (d₀.tick i').index with r|r
  · exact u.same_group a b' c c' e r
  exact (u.same_group a b c' c e.symm r).symm

end Correct
end
end FastLDMI.Tier.Balance
