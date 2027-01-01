import FastLDMI.Numeric.Dynamic.Level

/-!
# Extending real openings and committing a prefix of observations

A continuation cannot undo a saved flip already exposed in the same
expansion. This implies additivity of the actual work and inclusion
of the earlier candidates in the final candidate mask. The charge
handles both prefix-only observations and full observation of a single
consumption's candidates.
-/

open Finset

namespace FastLDMI.Numeric.Dynamic

open Scaling

variable {I : Type} [Fintype I] [DecidableEq I]
    {old now : I → Mark} {o v w : Finset I}

def Extends (o v w : Finset I) : Prop :=
  ∀ i, Bits.flag o i ≠ Bits.flag v i → Bits.flag w i = Bits.flag v i

theorem Extends.additive (h : Extends o v w) :
    flips o w = flips o v + flips v w := by
  unfold flips
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases e : Bits.flag o i = Bits.flag v i
  · simp [e]
  · simp [h i e,e]

theorem Extends.include_candidates (h : Extends o v w) (old : I → Mark) :
    candidate old o v ⊆ candidate old o w := by
  intro i hi
  obtain ⟨_,ne,c⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [h i ne]
  exact ⟨ne,c⟩

structure Observation (old now : I → Mark) (o v w : Finset I) : Prop where
  same : Extends o v w
  update : ∀ i ∈ candidate old o v, now i = (old i).update (Bits.flag w i)
  rest : ∀ i, now i = old i ∨ (now i).seen = some (Bits.flag w i)

theorem Observation.paid (h : Observation old now o v w) :
    (candidate old o v).card ≤ changed old now :=
  candidate_bound (h.same.include_candidates old) h.update

theorem Observation.full (eq : ∀ i, now i = if i ∈ candidate old o v
      then (old i).update (Bits.flag v i) else old i) :
    Observation old now o v v := by
  refine ⟨fun _ _ => rfl,fun i hi => by rw [eq,if_pos hi],?_⟩
  intro i
  rw [eq]
  split
  · exact Or.inr (Mark.seen_update _ _)
  · exact Or.inl rfl

variable {B A J a r s fee : ℕ}

def wallet (fee r : ℕ) (old : I → Mark) (o : Finset I) :=
  r + 2*fee*debt old o

def factor (A J : ℕ) := A + 1 + 4*J

theorem Observation.settle (h : Observation old now o v w) (pos : 0 < B)
    (cap : (candidate old o w).card ≤ J * (1 + changed old now))
    (work : a + s ≤ r + fee*(A*B + 2*flips o w + changed old now)) :
    a + wallet fee s now w ≤ wallet fee r old o +
      factor A J * fee * (B + changed old now) := by
  have count := flip_payment (u:=o) h.rest
  have debit : 2*flips o w + 2*debt now w ≤
      2*debt old o + 4*J*(1+changed old now) := by
    rw [Nat.mul_assoc 4]
    omega
  have charge : A*B + 2*flips o w + changed old now + 2*debt now w ≤
      2*debt old o + factor A J * (B + changed old now) := by
    have e := Nat.mul_le_mul_left (4*J) (show 1 + changed old now ≤ B + changed old now by omega)
    have b : A*B + changed old now + 4*J*(B + changed old now) ≤
        factor A J * (B + changed old now) := by
      unfold factor
      ring_nf
      omega
    omega
  unfold wallet
  calc
    _ = a + s + fee*(2*debt now w) := by ring
    _ ≤ r + fee*(A*B + 2*flips o w + changed old now) + fee*(2*debt now w) :=
      Nat.add_le_add_right work _
    _ = r + fee*(A*B + 2*flips o w + changed old now + 2*debt now w) := by ring
    _ ≤ r + fee*(2*debt old o + factor A J * (B + changed old now)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ charge) _
    _ = _ := by ring

theorem Observation.consume (h : Observation old now o v v) (pos : 0 < B)
    (work : a + s ≤ r + fee*(B + flips o v)) :
    a + wallet fee s now v ≤ wallet fee r old o + 6*fee*(B + changed old now) := by
  apply h.settle (A:=1) (J:=1) pos
  · have := h.paid
    omega
  · exact work.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end FastLDMI.Numeric.Dynamic
