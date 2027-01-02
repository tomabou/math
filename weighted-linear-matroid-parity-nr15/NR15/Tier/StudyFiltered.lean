import NR15.Tier.StudyScalar
/-! Passing the filtered labels back to the test chart only
requires adjoining the empty label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal Chart
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
theorem zero_padded {p : ℕ} {A : Matrix (Option (Axis p)) (Option (Axis p)) F}
    {z : Option (Axis p) → F} (g : Response F (padded A (region ∅)) z) (i : Axis p) :
    z (some i) = 0 := by
  by_cases n : z = 0
  · rw [n];rfl
  exact (g.line n).kill.1 _ (by simp [region])

theorem initial_label (h p : ℕ) :
    unextended h (∅ : Selection p) = ∅ := by
  simp [unextended,Extra.encode]

theorem inject_label (h p : ℕ) :
    Function.Injective (unextended (p:=p) h) := by
  intro J K w
  ext i
  rw [← Extra.mem_first J (∅ : Selection h),← Extra.mem_first K (∅ : Selection h),← unextended,
    ← unextended,w]

namespace Witness.Endpoint.Feedback
variable (f : e.Feedback)

theorem restore {key : Selection t.pairs → ℤ}
    (inj : Function.Injective key)
    (h : ∀ J K, key J < key K → charge t x J ≤ charge t x K) :
    greedy F f.completeCol (key ∘ unextended (extra t.a)) =
      insert ∅ ((unextended (extra t.a)) ⁻¹' greedy F f.shown key) := by
  have s : greedy F f.restrictedCol (key ∘ unextended (extra t.a)) =
      (unextended (extra t.a)) ⁻¹' greedy F f.shown key :=
    Set.ext fun i => (f.restricted_greedy inj h i).symm
  have empty : (unextended (p:=t.x.pairs) (extra t.a) ∅ : Selection t.pairs) = ∅ := initial_label _ _
  rw [← s]
  apply add_scalar (u:=f.scalar ∘ unextended (extra t.a))
  · intro i
    funext j
    cases j <;> rfl
  · exact (congrArg f.scalar empty).trans f.vacant
  · exact funext fun i => zero_padded (f.lays ∅) i
  intro J n q
  have l := f.strict (unextended (extra t.a) J)
    (fun r => n (inject_label _ _ (r.trans (initial_label _ _).symm))) q
  apply lt_of_eq_of_lt (congrArg key empty)
  rcases lt_trichotomy (key ∅) (key (unextended (extra t.a) J)) with z|z|z
  · exact z
  · rw [← inj z] at l
    simp [charge] at l
  have y := h _ _ z
  exact (l.not_ge (by simpa [charge] using y)).elim

end Witness.Endpoint.Feedback
end NR15.Tier.Study
