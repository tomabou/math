import FastLDMI.Global.Finder.Rename

/-! # An opening for one axis forces a lost unit of every shared depth at that axis -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

variable {m : V → V}

theorem pinned (z : Arbor.Change P x L d u) (C : Finset V) (m : V → V) (i : V)
    (a : below (Grove.layer C m x d u) i ≠ none) :
    d.mode i = .pin := by
  unfold below at a
  simp only [Grove.layer,Grove.node,z.same (z.rename_group i)] at a
  cases v : d.mode i with
  | pin => rfl
  | off =>
    obtain ⟨e,_⟩ := same_group z C i (.inr (by rw [v];decide))
    exfalso; apply a
    rw [v,e]
    exact (z.old.stored i trivial).no_packet
  | full =>
    exfalso; apply a
    rw [v]
    simp only
    split
    · simp [packet,z.time.positive.ne']
    rename_i n
    obtain ⟨e,_⟩ := same_group z C i (.inl n)
    rw [e]
    have w := z.old.stored i trivial
    generalize x.nodes (x.m i) = t at w ⊢
    cases w with
    | point | pair => rfl
    | fork b _ => simp [Grove.prolong,packet,(add_pos b.positive z.time.positive).ne']

theorem pin_joint (z : Arbor.Change P x L d u) (a : d.mode i = .pin) (j : V) :
    joint (stage P.mate x d u) i j ≤ joint x i j := by
  change (if rename x d i = rename x d j then depth i j
    (replace P.mate x d u (rename x d i)) else 0) ≤ _
  split
  case isFalse => exact joint_nonneg ..
  rename_i p
  have g : d.mode i ≠ .full := by rw [a];decide
  rw [replace,z.same (z.rename_group i),a,show rename x d i = x.m i from if_neg g,
    joint,if_pos (z.single g (z.rename_iff.mp p))]
  exact Meter.shorter_le _ _ _ z.time.positive.le

/-- Every depth change yields a bound against an arbitrary witness axis.
Existence of the common loss amount lets the caller work with any order
statistic of these depths. -/
def Tide (C : Finset V) (x y : Store V K) (u : ℤ) :=
  ∀ i ∈ C, ∃ s, s ≤ u ∧ Loss s (path C x i) (path C y i) ∧
    ∀ j ∈ C, joint y i j ≤ joint x i j + (u-s)

end Path

end
end FastLDMI.Global.Finder
