import FastLDMI.World.Table

/-! # Exact cost at any singleton prices, including odd intermediate values -/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle Port
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Bed V K} {L : Matrix V V K}
  {q : V → ℤ} {t J : Finset V} {i : V}

def Equality (P : Input V K) (q : V → ℤ) (t : Finset V) :=
  ∃ J, P.paired id J ∧ Reg P.mat (J ∆ t) ∧ cost P.pay J = -cost q t

theorem amount (P : Input V K) (x : Bed V K) (L : Matrix V V K) (t : Finset V) :
    cost (assembly P x L t).q t = -cost x.q t := by
  change ∑ i ∈ t, flipPrice x.q t i = -∑ i ∈ t, x.q i
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun _ h => if_pos h

theorem bill (P : Input V K) (x : Bed V K) (L : Matrix V V K) (t J : Finset V) :
    (assembly P x L t).fee J = cost P.pay J :=
  P.join_pay id _ _ _ J

namespace Surface
variable (a : Surface P All x L)
include a

omit [Fintype V] in
theorem isolated_at (s : Singles P t) : Isolated id t x.m := by
  have f := fun i h => a.single (i := i) trivial (s i h)
  exact ⟨fun _ _ _ _ y => y,f,
    fun i h j e => a.isolated trivial (s i h) trivial (e.trans (f i h).symm)⟩

theorem value (s : Singles P t) (b : Alt P.mat) (y : P.paired id J)
    (r : Reg P.mat (J ∆ t)) : -cost x.q t ≤ cost P.pay J := by
  have v := (a.physical s b).bound ((a.leg t J).mpr y) r
  rwa [amount,bill] at v

theorem equality (s : Singles P t) (b : Alt P.mat) :
    Equality P x.q t ↔
      ∃ d, Distinct x.m d ∧ Reg (tight x.q x.B) (spread x.m d ∪ t) := by
  have e := Table.equality_support (a.full s b) (a.physical s b)
  change (∃ J, (assembly P x L t).legal J ∧ Reg P.mat (J ∆ t) ∧
    (assembly P x L t).fee J = cost (assembly P x L t).q t) ↔
      ∃ d, Distinct x.m d ∧ Reg (tight (flipPrice (flipPrice x.q t) t) x.B) (spread x.m d ∆ t) at e
  simp only [a.leg,amount,bill,flip_twice] at e
  refine e.trans (exists_congr fun d => and_congr_right fun p => ?_)
  have u := (a.isolated_at s).disjoint p
  rw [image_id] at u
  rw [symmDiff_eq_union u]

theorem pivotable (s : Singles P t) (b : Alt P.mat) (i : V) :
    Motion.Pivotable x.m (tight x.q x.B) t i ↔ i ∈ t ∧
      ∃ j ∈ t, i ≠ j ∧ Equality P x.q {i,j} := by
  refine and_congr_right fun p => exists_congr fun j => and_congr_right fun r =>
    and_congr_right fun _ => (a.equality ?_ b).symm
  intro k z
  exact s _ ((show ({i,j} : Finset V) ⊆ t by grind) z)

end Surface
end
end FastLDMI.Arbor
