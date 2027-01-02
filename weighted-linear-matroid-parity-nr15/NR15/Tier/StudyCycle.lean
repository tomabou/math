import NR15.Tier.StudyStable
import NR15.Tier.StudySignal
import NR15.Trace.Border

/-! Invariance of the signed test through all intervening repacks.
The derivation uses the full physical graph only at one digit at a time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Branched NR15.Digit NR53.Phase
open NR15.Trace Matrix SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}

theorem eq_changed {p : ℕ} {C B : Chart.Form F p} {U : Chart.Change F p}
    (v : SameGraph C B U) : B = changed C U := by
  have q (x : Chart.Axis p → F) : B *ᵥ x = changed C U *ᵥ x := by
    obtain ⟨x,rfl⟩ := U.vec.surjective x
    exact (v x).trans ((NR15.Trace.same U C) x).symm
  ext i j
  have w := congrFun (q (axis F j)) i
  change _ ⬝ᵥ axis F j = _ ⬝ᵥ axis F j at w
  rwa [dot_axis,dot_axis] at w

namespace Record
variable (u : Record s) (j : SignedTerminal.Job F)

def stage (s : Passes F σ) (j : SignedTerminal.Job F) (k : ℕ) :=
  j.t.stage k (j.t.current s k) (j.t.carried s k).property
abbrev sheet (k : ℕ) := u.x (stage s j k)
abbrev f (j : SignedTerminal.Job F) := trial j.t.x.pairs j.d

theorem strict (s : Passes F σ) (k : ℕ) : Strict (stage s j k) :=
  fun a => ⟨j.t.seed,j.t.stamp.basis,fun _ b n => j.t.intermediate j.unique k a b n⟩

theorem advance (k : ℕ) : j.t.current s (k+1) = pack (stage s j k) (u.sheet j k) := by
  rw [Shift.Task.current,Shift.Task.carried]
  exact u.eq _

theorem stationary (k : ℕ) : after (stage s j k) (u.sheet j k) = j.t.seed := by
  have e := j.t.stable_each s j.unique (k+1)
  rw [u.advance] at e
  exact e

def a : ℕ → Mem F
  | 0 => j.d
  | k+1 => Study.next (params (stage s j k) (u.sheet j k) (a k))

def Exact (k : ℕ) (U : Chart.Change F j.t.x.pairs) :=
  Chart.Quotient (physical j.t.x (j.t.current s k)) j.t.seed (changed j.C U) ∧
    trial j.t.x.pairs (u.a j k) = U.cov (f j)

theorem entered (k : ℕ) (b : Witness (stage s j k) (u.sheet j k))
    {U : Chart.Change F j.t.x.pairs} (q : u.Exact j k U) :
    ∃ V : Chart.Change F j.t.x.pairs, SameGraph j.C b.visible V ∧
      b.small (u.a j k) = V.cov (f j) := by
  have h := u.stationary j k
  have s₀ : SameSide (after (stage s j k) (u.sheet j k)) (changed j.C U) := by
    rw [h]; exact changed_same j.same U
  have q₀ : Chart.Quotient (physical j.t.x (j.t.current s k))
      (after (stage s j k) (u.sheet j k)) (changed j.C U) := by rw [h];exact q.1
  obtain ⟨R,v,l⟩ := b.gate q₀ s₀ (changed_alt j.alt U)
  refine ⟨_,(NR15.Trace.same U j.C).trans l,?_⟩
  exact (b.entry_eq (u.a j k) v).trans (congrArg _ q.2)

theorem exact_all (k : ℕ) : ∃ U, u.Exact j k U := by
  induction k with
  | zero =>
    have h : SameGraph j.C j.C (Axes.one F (pairTag (p:=j.t.x.pairs))) := fun _ => rfl
    refine ⟨Axes.one F (pairTag (p:=j.t.x.pairs)),?_⟩
    unfold Exact
    rw [← eq_changed h]
    exact ⟨j.initial,rfl⟩
  | succ k ih =>
    obtain ⟨U,q⟩ := ih
    obtain ⟨b⟩ := (u.completed (stage s j k) (strict j s k)).witness
    obtain ⟨V,y,w⟩ := u.entered j k b q
    obtain ⟨d⟩ := b.report
    have l := y.trans d.graph
    refine ⟨V.thenUse d.shift,?_⟩
    unfold Exact
    rw [← eq_changed l,u.advance]
    refine ⟨?_,?_⟩
    · rw [← u.stationary j k]
      exact d.packed
    rw [a]
    exact (d.advanced (u.a j k)).trans (congrArg _ w)

theorem presented (k : ℕ) (b : Witness (stage s j k) (u.sheet j k)) :
    ∃ V : Chart.Change F j.t.x.pairs, SameGraph j.C b.visible V ∧
      b.small (u.a j k) = V.cov (f j) := by
  obtain ⟨_,q⟩ := u.exact_all j k
  exact u.entered j k b q

end Record
end NR15.Tier.Study
