import GMP.Local.Silence

/-!
# Extension from the original coordinates
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

variable (run : Change.Lineage G.matrix s t h.code)

noncomputable def standing (x : Node n m) : SignalSpace n m :=
  if yes : h.major x then h.wave run yes else 0

theorem standing_live (x : Node n m) : h.Carrier (h.standing run x) := by
  rw [standing]
  split
  · exact h.wave_live (by assumption) (h.waveform _ _)
  intro _ nz
  exact (nz rfl).elim

theorem standing_reply (x y : Node n m) :
    face t (h.standing run x) y = h.K0 y x := by
  rw [standing]
  split
  · exact (h.waveform _ _).image _
  next no =>
    rw [h.K0_symm,h.K0_minor no]
    simp [face]

theorem standing_cell (ok : h.major y) (x : Node n m) :
    h.standing run x y = atom x y := by
  rw [standing]
  split
  next valid =>
    have eq := congrFun (h.wave_part valid (h.waveform run valid)) y
    rwa [majorPart,ite_eq_left ok] at eq
  next no =>
    exact (ite_eq_right (fun e : x = y => no (e.symm ▸ ok))).symm

noncomputable def extendMajor (C : SignalSpace n m) (x : Node n m) :=
  ∑ i, h.standing run i x * h.majorPart C i

theorem extend_live (C : SignalSpace n m) : h.Carrier (h.extendMajor run C) := by
  intro x nz
  obtain ⟨i,_,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact h.standing_live run i x (mul_ne_zero_iff.mp ne).1

theorem extend_reply (C : SignalSpace n m) (x : Node n m) :
    face t (h.extendMajor run C) x = (h.K0 *ᵥ h.majorPart C) x := by
  simp only [face,extendMajor,mul_sum,← mul_assoc]
  rw [sum_comm,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← h.standing_reply run i x]
  rfl

theorem extend_cell (C : SignalSpace n m) (ok : h.major x) :
    h.extendMajor run C x = C x := by
  simp only [extendMajor,h.standing_cell run ok,atom,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,↓reduceIte]
  exact ite_eq_left ok

end GMP.Panels.FrozenChart
