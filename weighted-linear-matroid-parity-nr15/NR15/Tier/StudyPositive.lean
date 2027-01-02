import NR15.Tier.StudyPlain
/-! Any nonempty selection with a scalar coefficient is a strictly
more expensive ordinary completion. This statement applies before
dismissing old auxiliary pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}

theorem positive (b : Witness t x) {J : Selection t.pairs} (n : J ≠ ∅)
    (q : NonsingularOn b.A (Drain.scope b.τ (tag t) J ∅)) :
    0 < charge t x J := by
  have empty : axes b.m b.g ∅ = ∅ := by
    ext i; simp [Branched.member]
  have m : NR53.Completed t.array.matrix (take t x ∆ J) ∅ := by
    apply (b.q.base.test J ∅ (Subset.refl _)).mp
    have g := b.q.scope b.c J ∅
    have z := (congrArg (Drain.scope b.τ (tag t) J) empty.symm).trans g
    exact Eq.mp (congrArg (NonsingularOn b.A) z) q
  have v := b.cert.openFrame.prepared.valid
  have u := b.cert.openFrame.unique
  unfold Snapshot.valid at v
  rw [b.cert.empty] at u v
  have l : 0 ≤ slack (costAt t x) (t.read x).dual (take t x) ∅ (take t x ∆ J) ∅ :=
    ((t.read x).dual.nonneg _ _).trans (v.lower _ _ (Subset.refl _) m)
  have r : 0 < slack (costAt t x) (t.read x).dual (take t x) ∅ (take t x ∆ J) ∅ := by
    by_contra! k
    have g := u _ ⟨m,Subset.refl _,le_antisymm k l⟩
    exact n ((symmDiff_symmDiff_cancel_left (take t x) J).symm.trans
      ((congrArg (fun H => take t x ∆ H) g).trans (by simp)))
  change 0 < cost (costAt t x) (take t x ∆ J) + _ + _ -
    (cost (costAt t x) (take t x) + _ + _) at r
  have c : charge t x J = 2*(cost (costAt t x) (take t x ∆ J) - cost (costAt t x) (take t x)) := fee_sum J
  rw [c]
  omega

namespace Endpoint.Feedback
variable (f : e.Feedback)

theorem strict (J : Selection t.pairs) (n : J ≠ ∅) (h : f.scalar J ≠ 0) :
    0 < charge t x J := by
  obtain ⟨_,u⟩ := f.use J
  apply b.positive n
  refine e.known.test (Z:=∅) (by simp) ⟨_,⟨_,_,u⟩,?_⟩
  rw [fixedAxes,toList_empty,word,one_mul,f.full,vac_push]
  exact h

theorem vacant : f.scalar ∅ = 1 := by
  have l : f.L ∅ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i
    simp [(f.words ∅).2]
  rw [scalar,l,term,word,Form.one,map_one]

end Endpoint.Feedback
end NR15.Tier.Study.Witness
