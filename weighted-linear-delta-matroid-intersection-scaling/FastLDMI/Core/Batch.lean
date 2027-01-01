import FastLDMI.Core.Bridge

/-!
# Fixed-price batches with physical witnesses

The trace below retains both matrices on every step and the original
sets of indices. The score in the report is computed from the supports.
The masks used in the counting argument are never computed by the solver.
-/
open Finset LDMI LDMI.Check
open scoped symmDiff
namespace FastLDMI

structure Layout {T I : Type} (D : Data T I) : Prop where
  terms : D.terms.Nodup
  pairs : D.pairs.Nodup
  cover : ∀ i, i ∈ D.terms

namespace Chart
open Bits
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {S U : Chart T I K} {t u : Finset T} {d e : Finset I}
  {B : Mat (Axes T I) K} {L : CutList T} {a : ℕ}
  {D : Data T I} {c : Cap} {r : Report}

/-- No tight extension of an earlier retained support using at most b pairs
can increase its set of terminals. -/
def exhaustedAt (S : Chart T I K) (t : Finset T) (d : Finset I) (b : ℕ) : Prop :=
  ∃ v ⊆ t, ∃ f ⊆ d, S.tight v f ∧
    ∀ w g, S.tight w g → g.card ≤ b → v ⊆ w → f ⊆ g → w = v

theorem exhaustedAt.view (nn : S.nonneg) (p : Layout D) (h : S.exhaustedAt t d a) :
    Nonempty (Exhausted (S.view nn) D.pairs (flag t) (flag d) a) := by
  obtain ⟨v,hv,f,hf,_,maximal⟩ := h
  refine ⟨⟨fun _ g => (Bits.set g).card ≤ a,flag v,flag f,?_,?_,?_,?_⟩⟩
  · simpa [Bits.contains]
  · simpa [Bits.contains]
  · intro w g _ sz
    rwa [Bits.size _ p.pairs D.covered] at sz
  · intro w g tight small ht hd
    rw [Bits.contains,set_flag] at ht hd
    rw [← maximal _ _ tight small ht hd,flag_set]

def capBound (D : Data T I) (c : Cap) := min D.ceiling (D.M*c.root)
def afterCap (c : Cap) (g : ℕ) := if g = c.goal then c.up else start

inductive Batch (D : Data T I) : Chart T I K → Cap → Chart T I K → Report → Prop
  | finish {Q : Chart T I K} {q} (done : Q.live = ∅) :
      Batch D Q q Q (stop 0)
  | failed {Q : Chart T I K} {q} (done : Q.stopped) :
      Batch D Q q Q (lastTry q)
  | more {Q V : Chart T I K} {q : Cap} {t d B g s}
      (step : Q.Step t d B) (sat : Q.saturated t d)
      (gain : t.card = 2*g) (pos : 0 < g) (size : g ≤ q.goal)
      (short : g < q.goal → Q.exhaustedAt t d (capBound D q))
      (tail : Batch D (Q.forward B t d D.charge) (afterCap q g) V s) :
      Batch D Q q V (addStep q d.card g s)


namespace Batch

theorem trace (p : Layout D) (tr : Batch D S c U r) (nn : S.nonneg) :
    Trace D (S.view nn) c r := by
  induction tr with
  | finish => exact .leave _ _
  | failed => exact .fail _ _
  | @more Q V q v f B g s step sat gain pos size short _ ih =>
    have tail := ih (step.next_nonneg nn D.charge)
    rw [step.view_advance nn D.pairs p.pairs D.covered D.charge] at tail
    have active : Mask.active (flag v) := by rw [Bits.active,set_flag,← card_pos]; omega
    have terms : Mask.sz D.terms (flag v) = 2*g := by
      rw [Bits.size _ p.terms p.cover,set_flag,gain]
    have cnt : Mask.sz D.pairs (flag f) = f.card := by
      rw [Bits.size _ p.pairs D.covered,set_flag]
    rw [← cnt]
    rcases size.eq_or_lt with eq|lt
    · subst g
      rw [afterCap,if_pos rfl] at tail
      exact .full (view_max nn sat) active terms tail
    · rw [afterCap,if_neg lt.ne] at tail
      obtain ⟨done⟩ := (short lt).view nn p
      exact .short (view_max nn sat) active terms pos lt done tail

theorem ended (tr : Batch D S c U r) : U.stopped := by
  induction tr with
  | finish done =>
    intro v f h
    have a := h.1.1
    rw [done,subset_empty] at a
    simp [a]
  | failed h => exact h
  | more _ _ _ _ _ _ _ ih => exact ih

theorem lower (tr : Batch D S c U r) (lo : S.lower L) : U.lower L := by
  induction tr with
  | finish | failed => exact lo
  | more h _ _ _ _ _ _ ih => exact ih (h.next_lower lo _)

theorem live (tr : Batch D S c U r) :
    S.live.card = 2*r.gains + U.live.card := by
  induction tr with
  | finish | failed => simp [stop,lastTry]
  | @more Q V q v f B g s step _ gain _ _ _ _ ih =>
    have h := step.chosen.1.1
    have l := card_le_card h
    simp only [forward,card_sdiff_of_subset h] at ih
    simp only [addStep]
    omega

theorem total (p : Layout D) (tr : Batch D S c U r) (nn : S.nonneg) :
    ∃ v f, S.tight v f ∧ v.card = 2*r.gains ∧ f.card = r.flips := by
  obtain ⟨v,f,h,b,d⟩ := (tr.trace p nn).compose
    (by rw [view_tight,set_zero,set_zero]; exact tight_empty _)
  rw [Bits.size _ p.terms p.cover] at b
  rw [Bits.size _ p.pairs D.covered] at d
  exact ⟨_,_,h,b,d⟩

end Batch
end Chart
end FastLDMI
