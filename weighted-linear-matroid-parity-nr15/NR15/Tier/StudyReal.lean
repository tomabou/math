import NR15.Tier.StudyAmount

/-! Pulling the monochromatic column back to the signed test.
The change is uniform across all supports and nonzero cofactor lines. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR15.Trace SignedTerminal Chart
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {p : ℕ}

theorem same_labels (J : Selection p) : UnionOf pairTag (region J) := by
  intro i j h
  have w : i.1 = j.1 := (Prod.mk.inj h).1
  simp [region,w]

theorem copy_test (C B : Chart.Form F p) (V : Chart.Change F p) (a b : Axis p → F)
    (T : Selection p → Option (Axis p) → F)
    (q : SameGraph C B V) (e : b = V.cov a)
    (g : ∀ J, Response F (padded (border B b) (region J)) (T J)) :
    ∃ v : Selection p → Option (Axis p) → F,
      (∀ J, Response F (padded (border C a) (region J)) (v J)) ∧
      ∀ key : Selection p → ℤ, greedy F v key = greedy F T key := by
  subst b
  refine ⟨joined V.inv ∘ T,fun J => (q.kernel (same_labels J) a).symm.transport (g J),?_⟩
  exact fun key => greedy_map_of_left (joined V.inv) (joined V) (fun J => joined_right _ _) key

namespace Record
variable {σ : ℝ} {s : Passes F σ} (u : Record s) (j : SignedTerminal.Job F)

theorem tested (k : ℕ)
    (b : Witness (stage s j k) (reset (stage s j k) (u.sheet j k))) :
    ∃ V : Chart.Change F j.t.x.pairs, SameGraph j.C b.visible V ∧
      b.small (u.a j k) = V.cov (f j) := by
  obtain ⟨U,q⟩ := u.exact_all j k
  have y : after (stage s j k) (reset (stage s j k) (u.sheet j k)) = j.t.seed := u.stationary j k
  have p : Chart.Quotient (physical j.t.x (j.t.current s k))
      (after (stage s j k) (reset (stage s j k) (u.sheet j k))) (changed j.C U) := by rw [y];exact q.1
  have r : SameSide (after (stage s j k) (reset (stage s j k) (u.sheet j k))) (changed j.C U) := by
    rw [y];exact changed_same j.same _
  obtain ⟨_,v,l⟩ := b.gate p r (changed_alt j.alt U)
  refine ⟨_,(NR15.Trace.same U j.C).trans l,?_⟩
  exact (b.entry_eq (u.a j k) v).trans (congrArg _ q.2)

end Record
end NR15.Tier.Study
