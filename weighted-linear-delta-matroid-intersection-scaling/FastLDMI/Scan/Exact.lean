import FastLDMI.Scan.Cross
import FastLDMI.Scan.Witness

/-!
# Exactness of the static search for every linear test

This is simultaneously an external and an internal statement. For a
full group, restricting the table to its block and using the computed
label as the only source detects exactly the columns in that group.
-/
open Matrix LDMI
open scoped Matrix
namespace FastLDMI.Star.Frame
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {hub : V → V} {p : Frame hub} {i : V}

omit [Fintype V] in
theorem admits (x : p.mode i = .full) (f : V → F) : p.In f (p.cut i f) := by
  constructor
  · intro j y
    exact if_neg fun t => by rw [p.same t,x] at y; contradiction
  · intro j y
    exact if_neg fun t => by rw [p.same ((p.group j).symm.trans t),x] at y; contradiction
  · intro j _
    by_cases e : p.tag j = p.tag i
    · refine ⟨1,?_⟩
      rw [one_smul]; exact p.cut_eq.mpr fun k h => if_pos (h.trans e)
    · refine ⟨0,?_⟩
      rw [zero_smul,← p.cut_zero j]
      exact p.cut_eq.mpr fun k h => if_neg (fun t => e (h.symm.trans t))

end FastLDMI.Star.Frame

namespace FastLDMI.Scan.State
open Star Star.Generic
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {i : V} {r : V → K}

def readout (s : State V K) (r : V → K) (i : V) := r i - s.coeff i * r (s.side i)
def detects (s : State V K) (r : V → K) := ∃ i, 0 < s.stamp i ∧ s.readout r i ≠ 0

namespace Closed
variable (a : Proper D) (h : s.Closed a.model)
include h

theorem covers : h.valid.frame.Out (vec (s.label D)) a.system.w := by
  have L := local_system h.valid.frame a.fix a.alt D.c (s.label D)
  exact L.upper (h.source (incl V K)) (h.cross (incl V K))

theorem detects_iff (r : V → K) : s.detects r ↔ Pass D.hub D.B D.c r := by
  refine ⟨?_,?_⟩
  · rintro ⟨i,n,t⟩
    exact a.detect (h.valid.sound n) (by rw [vector_dot]; exact t)
  · rw [pass_iff a.fix a.alt]
    intro e
    by_contra bad
    have silent : s.Silent (incl V K) (vec r) := by
      intro i n
      change lift (incl V K) r ⬝ᵥ _ = _
      rw [lift_dot,vector_dot,at_zero]
      by_contra k
      exact bad ⟨i,n,k⟩
    exact e (h.kills silent (h.covers a))

theorem cut_detects (r : V → K) (i : V) :
    s.detects (h.valid.frame.cut i r) ↔
      ∃ j, s.tag j = s.tag i ∧ 0 < s.stamp j ∧ s.readout r j ≠ 0 := by
  constructor
  · rintro ⟨j,n,t⟩
    have g := h.valid.local_col n
    by_cases e : s.tag j = s.tag i
    · exact ⟨j,e,n,by
        unfold readout at *
        simpa [Frame.cut,Valid.frame,e,g.trans e] using t⟩
    · have f : s.tag (s.side j) ≠ s.tag i := fun q => e (g.symm.trans q)
      exact (t (by simp [readout,Frame.cut,Valid.frame,e,f])).elim
  · rintro ⟨j,e,n,t⟩
    exact ⟨j,n,by simpa [readout,Frame.cut,Valid.frame,e,(h.valid.local_col n).trans e] using t⟩

theorem internal_iff (x : s.mode i = .full) (r : V → K) :
    Pass D.hub (h.valid.frame.inside D.B) (h.valid.frame.cut i (s.label D)) r ↔
       Pass D.hub D.B D.c (h.valid.frame.cut i r) := by
  let p := h.valid.frame
  let f := s.label D
  let φ := incl V K
  let T := build a.fix (p.inside_alt a.alt) (p.cut i f)
  have loc : p.Local a.system T := local_system p a.fix a.alt D.c (p.cut i f)
  have full : p.mode i = .full := x
  have source : T.c = p.cut i (vec f) := vec_cut p i f
  rw [pass_iff a.fix (p.inside_alt a.alt),pass_iff a.fix a.alt]
  change (vec r ⬝ᵥ T.w ≠ 0) ↔ vec (p.cut i r) ⬝ᵥ a.system.w ≠ 0
  constructor
  · intro z bad
    have q : s.Silent φ (vec (p.cut i r)) := by
      intro j n
      exact (h.valid.sound n : a.system.Reach (vec (s.vector j))).lower
        a.deriv (constant a.fix a.alt D.c (p.cut i r)) bad
    have t : p.Out (vec f) T.w := by
      rw [System.w,source]
      exact loc.transfer (Frame.admits full _)
    have e : p.cut i T.w = T.w := by
      rw [System.w,loc.cut_Q,source,Frame.cut_cut]
    have b := h.kills q t
    rw [vec_cut,Frame.cut_dot,e] at b
    exact z b
  · intro z
    obtain ⟨t,eq⟩ := loc.internal (h.source φ) (h.cross φ) full
    rw [vec_cut,Frame.cut_dot,eq,dotProduct_smul] at z
    rw [System.w,source]
    exact fun b => z ((congrArg (t • ·) b).trans (smul_zero _))

theorem local_tests (x : s.mode i = .full) (r : V → K) :
    Pass D.hub (h.valid.frame.inside D.B) (h.valid.frame.cut i (s.label D)) r ↔
      ∃ j, s.tag j = s.tag i ∧ 0 < s.stamp j ∧ s.readout r j ≠ 0 := by
  rw [h.internal_iff a x,← h.detects_iff a,h.cut_detects a]

end Closed
end
end FastLDMI.Scan.State
