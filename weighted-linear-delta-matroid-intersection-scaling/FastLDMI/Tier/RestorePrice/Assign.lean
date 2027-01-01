import FastLDMI.Tier.RestorePrice.Plan

/-! # One synthetic contact seat for every real axis of a detached part -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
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

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}


def label (g τ : V → V) (ρ : Move V) (i : V) :=
  if ρ.down (τ i) then g (ρ.other (τ i)) else g i

def quote (τ : V → V) (q : V → ℤ) := q ∘ τ

def blockRows (g τ : V → V) (ρ : Move V) (X : Matrix V V K) :=
  Matrix.of fun i j =>
    if ρ.down (τ i) ∧ label g τ ρ i = g j then X (τ i) j else 0

namespace Branch
variable (z : Branch ξ s α β ρ) (u : Shuttle ξ.mate τ)
include z u

theorem slot (a : ρ.down (τ i)) : ξ.mate i = i := by
  have t := u.fixed _ (z.real a)
  rwa [u.inverse] at t

theorem unchanged (a : ξ.mate i ≠ i) : label β.key τ ρ i = β.key i :=
  if_neg fun h => a (z.slot u h)

theorem shared : SameReal ξ.mate β.key (label β.key τ ρ) := fun _ h => (z.unchanged u h).symm

theorem active (a : ξ.mate i = i) (b : ρ.down (τ i) = false) :
    label β.key τ ρ i = i := by rw [label,b,if_neg (by decide : ¬false=true),z.child.clean.1 _ a]

theorem unused (a : ρ.down (τ i) = false) (b : ξ.mate i = i) (d : ξ.mate j = j)
    (r : label β.key τ ρ i = label β.key τ ρ j) : i = j := by
  rw [z.active u b a] at r
  by_cases t : ρ.down (τ j)
  · rw [label,if_pos t] at r
    exact (CleanAway z.child.clean b (z.other t) r).elim
  rw [z.active u d (by simpa using t)] at r
  exact r

theorem sibling₀ (a : ρ.down (τ i)) (b : label β.key τ ρ i = β.key j) :
    α.key (τ i) = α.key j ∧ ρ.down j = false ∧ ξ.mate j ≠ j := by
  rw [label,if_pos a] at b
  exact ⟨(z.target a).1.symm.trans (z.merges b),(z.sides b).symm.trans (z.target a).2,
    real_group z.child.clean (z.other a) b⟩

theorem other₀ (a : ρ.down (τ i)) (r : label β.key τ ρ i = label β.key τ ρ j)
    (d : ξ.mate j ≠ j) :
    α.key (τ i) = α.key j ∧ ρ.down j = false := by
  rw [z.unchanged u d] at r
  exact (z.sibling₀ u a r).imp_right And.left

theorem detached (d : ρ.down i) : Idle (label β.key τ ρ) (singles ξ.mate) i := by
  intro j w h
  have k := in_singles.mp w
  rw [z.unchanged u (z.real d)] at h
  by_cases t : ρ.down (τ j)
  · have r := (z.sibling₀ u t h).2.1
    rw [d] at r; contradiction
  rw [z.active u k (by simpa using t)] at h
  exact CleanAway z.child.clean k (z.real d) h

theorem both (a : PairAt ξ.mate i j)
    (r : label β.key τ ρ i = label β.key τ ρ j) :
    ρ.down (τ i) := by
  by_contra y
  exact a.diff (z.unused u (by simpa using y) a.first a.second r)

end Branch

end
end FastLDMI.Tier.RestorePrice
