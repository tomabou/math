import NR15.Tier.StudyFeedback
/-! Exact-price coordinates, using the tariff for the fixed source.
Only the account of a single label is used for this direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags

variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
theorem point_bid {I : Type} [DecidableEq I] (F : Type) [Field F]
    (p : I → ℤ) (u : ℤ) (i : I) :
    Bid p u (axis F i) (p i - u) ∧
    shadeRow p (-(p i-u+u)) (axis F i) = axis F i := by
  constructor
  · refine ⟨fun j h => ?_,i,by simp [axis],rfl⟩
    by_cases c : j = i
    · rw [c]
    exact (h (by simp [axis,Pi.single_eq_of_ne c])).elim
  funext j
  by_cases c : j = i
  · rw [c,shadeRow,ite_eq_left (by omega : -(p i-u+u)+p i = 0)]
  simp [shadeRow,axis,Pi.single_eq_of_ne c]

namespace Witness.Endpoint.Feedback
variable {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable (f : e.Feedback)

local notation "π" => rates (b:=b) (a:=a)
local notation "ω" => gauge (t:=t) (x:=x) (a:=a)
local notation "δ" => level (b:=b) (a:=a)

theorem bid {z : Fin b.n → F} {r : ℤ} (h : Bid π ω z r) (J : Selection t.pairs) :
    (z ⬝ᵥ f.termCol J ≠ 0 → r ≤ charge t x J) ∧
    shadeRow π (-(r+ω)) z ⬝ᵥ f.shown J = if r = charge t x J then z ⬝ᵥ f.termCol J else 0 := by
  obtain ⟨_,p⟩ := f.tagged J
  exact e.d.stack.root.tariff.test h (p.bound (fun i _ => (e.d.stack.saved.shape paint_odd).real i)).1

theorem observed (J : Selection t.pairs) (i : Fin b.n) :
    (f.termCol J i ≠ 0 → δ i ≤ charge t x J) ∧
    f.shown J i = if δ i = charge t x J then f.termCol J i else 0 := by
  obtain ⟨m,n⟩ := point_bid F π ω i
  have u := f.bid m J
  rwa [n,axis_dot,axis_dot] at u

theorem lower : Lower δ (charge t x) f.termCol := by
  intro J i m
  by_contra h
  exact m.not_ge ((f.observed J i).1 h)

theorem visible : f.shown = equalPart δ (charge t x) f.termCol :=
  funext fun J => funext fun i => (f.observed J i).2

theorem subset {key : Selection t.pairs → ℤ}
    (h : ∀ J K, key J < key K → charge t x J ≤ charge t x K) :
    greedy F f.shown key ⊆ greedy F f.trueCol key := by
  have q : f.termCol = extend e.d.u ∘ f.trueCol := funext f.physical
  rw [f.visible]
  have g := greedy_map_subset (extend (F:=F) e.d.u) f.trueCol key
  rw [← q] at g
  exact Set.Subset.trans (greedy_equalPart_subset f.lower h) g

end Witness.Endpoint.Feedback
end NR15.Tier.Study
