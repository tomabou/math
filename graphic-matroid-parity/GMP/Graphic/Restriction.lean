import GMP.Graphic.Shell

/-!
# Restriction across an earlier shell

One matrix R gives the surviving child coordinates, another matrix E
transfers the right side. The defect K.M R - E H.M is supported on
ordinary cross-block contacts and on the high bud. Checking the
conditions only requires matrix entries, with no assumption about
solutions of either system.
-/

namespace GMP.Graphic.Shell

open Matrix

variable {A : Type} {H K : Shell A} {v : Vec H.I} {e : A} {f : ℤ}

structure Restriction (H K : Shell A) where
  base : ℤ
  earlier : K.day < H.day
  occupied : base < K.t
  height : K.t ≤ H.t
  inside : A → Prop
  R : Mat K.I H.I
  E : Mat K.I H.I
  grade : ∀ i j, R i j ≠ 0 → K.level i ≤ H.level j
  rhs : ∀ i j, E i j ≠ 0 → H.prot j ∨ (¬K.prot i ∧ H.level j ≤ K.level i)
  contact : ∀ i j, (K.M * R - E * H.M) i j ≠ 0 →
    H.day - base ≤ H.level j ∨ (¬K.prot i ∧ H.day ≤ K.level i + H.level j)
  coordinate : ∀ e, inside e → ∀ j, (H.rep - K.rep * R) e j ≠ 0 →
      H.day - base ≤ H.level j

namespace Restriction

variable (r : Restriction H K)

def down (v : Vec H.I) := r.R *ᵥ v

theorem upper (lo : H.Low f v) : Below K.level (H.day-f) (r.down v) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : r.R i j = 0
  · exact mul_eq_zero_of_left z _
  · exact mul_eq_zero_of_right _ (lo j (hi.trans_le (r.grade i j z)))

theorem original (hb : r.base < f) (lo : H.Low f v) (he : r.inside e) :
    K.out (r.down v) e = H.out v e := by
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [out, out, down, mulVec_mulVec, ← Pi.sub_apply, ← sub_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : (H.rep - K.rep * r.R) e j = 0
  · exact mul_eq_zero_of_left z _
  · have := r.coordinate e he j z
    exact mul_eq_zero_of_right _ (lo j (by omega))

theorem image (hb : r.base < f) (ok : H.Valid f v) (lo : H.Low f v)
    (i : K.I) (test : K.level i < f ∨ K.prot i) :
    (K.M *ᵥ r.down v) i = 0 := by
  have rhs0 : (r.E *ᵥ (H.M *ᵥ v)) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases z : r.E i j = 0
    · exact mul_eq_zero_of_left z _
    apply mul_eq_zero_of_right
    rcases r.rhs i j z with hp|⟨np,le⟩
    · exact ok.protected_zero j hp
    · by_contra bad
      exact test.elim (fun t => t.not_ge ((ok.above j bad).trans le)) np
  have cross : ((K.M * r.R - r.E * H.M) *ᵥ v) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases z : (K.M * r.R - r.E * H.M) i j = 0
    · exact mul_eq_zero_of_left z _
    apply mul_eq_zero_of_right
    apply lo j
    rcases r.contact i j z with hp|⟨np,le⟩
    · omega
    · have := test.resolve_right np
      omega
  rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply, rhs0, sub_zero] at cross

theorem valid (hb : r.base < f) (ok : H.Valid f v) (lo : H.Low f v) :
    K.Valid f (r.down v) := by
  exact ⟨fun i hi => le_of_not_gt (fun h => hi (r.image hb ok lo i (.inl h))),
    fun i hi => r.image hb ok lo i (.inr hi)⟩

theorem small (eq : K.t = H.t) (s : H.Small v) : K.Small (r.down v) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : r.R i j = 0
  · exact mul_eq_zero_of_left z _
  · rw [eq] at hi
    exact mul_eq_zero_of_right _ (s j (hi.trans_le (r.grade i j z)))

theorem reads (eq : K.t = H.t) (he : r.inside e) (reader : K.ReadsLow e) : H.ReadsLow e := by
  intro f hf ht v ok lo
  have hb := r.occupied.trans (eq ▸ hf)
  have hk := r.valid hb ok lo
  have s := r.small eq (Low.toSmall lo ht)
  have d := r.earlier
  rw [← r.original hb lo he]
  exact reader f (by omega) (by omega) _ hk (hk.small_low s)

end Restriction
end GMP.Graphic.Shell
