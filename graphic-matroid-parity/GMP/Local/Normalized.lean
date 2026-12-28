import GMP.Local.Interior
import GMP.Local.Patch

/-!
# One exceptional kernel coordinate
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

theorem face_scalar (a : Bit) (C : SignalSpace n m) (x : Node n m) :
    face t (a • C) x = a * face t C x := by
  simp only [face,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ac_rfl

noncomputable def normalizeAt (i : ℕ) (Q : UMP.Selection m) (C : SignalSpace n m)
    (a : Bit) := C + a • h.weight i Q

theorem normalize_eq (x : Node n m) (a : Bit) :
    h.normalizeAt i Q C a x = C x + a * h.weight i Q x := rfl

theorem drop_at (nz : h.projected i Q z ≠ 0) (C : SignalSpace n m) :
    h.normalizeAt i Q C (C z) z = 0 := by
  rw [normalize_eq,Pf.nonzero _ (h.projection nz).2.2,mul_one,CharTwo.add_self_eq_zero]

theorem legal_normalize (hi : h.family.keep k i)
    (v : h.Legal i Q f C) (a : Bit) : h.Legal i Q f (h.normalizeAt i Q C a) := by
  refine ⟨?_,?_,?_⟩
  · intro x on
    by_cases ne : C x = 0
    · exact h.weight_inside i Q x (fun bad => on (by rw [normalize_eq,bad,ne,mul_zero,add_zero]))
    exact v.inside x ne
  · intro e me
    rw [normalizeAt,face_add,face_scalar,v.killed _ me,h.kill_weight hi _ _ me,mul_zero,add_zero]
  intro x mx active
  rw [normalizeAt,face_add,face_scalar,show face t (h.weight i Q) x = 0 from h.null x mx,
    mul_zero,add_zero] at active
  exact v.grade x mx active

theorem lower_remainder (hi : h.family.keep k i) (nz : h.projected i Q z ≠ 0)
    (v : h.Legal i Q f C) : h.LowAt i f (h.normalizeAt i Q C (C z)) :=
  h.zero_low hi nz (h.legal_normalize hi v _) (h.drop_at nz _)

theorem local_bound (hi : h.family.keep k i) (nz : h.projected i Q z ≠ 0)
    (v : h.Legal i Q f C) (high : h.day i < h.level x + f) :
    C x = C z * h.weight i Q x := by
  have eq : h.normalizeAt i Q C (C z) x = 0 :=
    not_not.mp fun on => high.not_ge (h.lower_remainder hi nz v x on)
  rw [normalize_eq] at eq
  exact add_eq_zero_iff_eq_neg.mp eq |>.trans (CharTwo.neg_eq _)

theorem easy_low (b : h.Bright i Q) (v : h.Legal i Q f C)
    (cheap : h.target i Q + f ≤ h.day i) : h.LowAt i f C := by
  obtain ⟨z,nz⟩ := b.seen
  intro x on
  by_contra! bad
  rw [h.local_bound b.keep nz v bad] at on
  have le := h.bound b.keep (mul_ne_zero_iff.mp on).2
  omega

theorem under_low (b : h.Bright i Q) (v : h.Legal i Q f C)
    (small : h.Under (h.target i Q) C) : h.LowAt i f C := by
  obtain ⟨z,nz⟩ := b.seen
  exact h.zero_low b.keep nz v (not_not.mp fun on =>
    (small z on).ne (h.projection nz).1)

theorem under_of_low (v : h.LowAt i f C) (lt : h.day i < u + f) :
    h.Under u C := fun y nz => by have := v y nz; omega

end GMP.Panels.FrozenChart
