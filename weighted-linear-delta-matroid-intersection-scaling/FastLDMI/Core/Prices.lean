import FastLDMI.Core.Refine
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Numeric prices and their meaning

The family of cuts can be arbitrary here. No laminarity assumption is
needed for the passage from two-terminal bounds to the full bound.
Lengths are natural numbers, while terminal prices and signed pair
costs are integers. A principal matrix still has all its rows even
after terminals become unavailable.
-/
open Finset LDMI
open scoped symmDiff
namespace FastLDMI

abbrev CutList (T : Type) := List (Finset T × ℕ)

variable {T I K : Type}

namespace CutList

variable [DecidableEq T]

def tax (L : CutList T) (t : Finset T) : ℤ :=
  (L.map fun e => if (t ∩ e.1).card % 2 = 1 then (e.2 : ℤ) else 0).sum

def lengthSum (L : CutList T) := (L.map Prod.snd).sum

@[simp] theorem tax_cons (e : Finset T × ℕ) (L : CutList T) (t : Finset T) :
    tax (e :: L) t =
    (if (t ∩ e.1).card % 2 = 1 then (e.2 : ℤ) else 0) + tax L t := by simp [tax]

@[simp] theorem tax_nil (t : Finset T) : tax [] t = 0 := rfl
@[simp] theorem tax_empty (L : CutList T) : tax L ∅ = 0 := by
  induction L <;> simp_all

theorem tax_nn (L : CutList T) (t : Finset T) : 0 ≤ tax L t := by
  induction L with
  | nil => exact le_rfl
  | cons c l ih => rw [tax_cons]; split <;> omega

theorem tax_subadd (L : CutList T) (t u : Finset T) :
    tax L (t ∆ u) ≤ tax L t + tax L u := by
  induction L with
  | nil => simp
  | cons c l ih =>
    rw [tax_cons,tax_cons,tax_cons,xor_inter,parity_xor]
    split_ifs <;> omega

theorem tax_invariant (L : CutList T) {t : Finset T}
    (h : tax L t = 0) (u : Finset T) : tax L (t ∆ u) = tax L u := by
  have f := tax_subadd L t u
  have g := tax_subadd L t (t ∆ u)
  rw [xor_cancel] at g
  omega

/-- Positive cuts separate no two endpoints of a tight augmentation. -/
theorem tax_zero_iff (L : CutList T) (t : Finset T) :
    tax L t = 0 ↔ ∀ e ∈ L, 0 < e.2 → (t ∩ e.1).card % 2 = 0 := by
  induction L with
  | nil => simp
  | cons c l ih =>
    have n := tax_nn l t
    rw [tax_cons,List.forall_mem_cons,← ih]
    split <;> omega

theorem tax_full (L : CutList T) (t : Finset T)
    (odd : ∀ e ∈ L, 0 < e.2 → (t ∩ e.1).card % 2 = 1) :
    tax L t = (lengthSum L : ℤ) := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    rw [List.forall_mem_cons] at odd
    rw [tax_cons,ih odd.2]
    have h := odd.1
    simp only [lengthSum,List.map_cons,List.sum_cons,Nat.cast_add]
    split <;> omega

def dist (L : CutList T) (i j : T) : ℤ :=
  (L.map fun e => if (i ∈ e.1 ↔ j ∈ e.1) then 0 else (e.2 : ℤ)).sum

theorem tax_pair (L : CutList T) {i j : T} (h : i ≠ j) :
    tax L {i,j} = dist L i j := by
  induction L with
  | nil => rfl
  | cons c l ih =>
    rw [tax_cons,ih]
    have he : dist (c :: l) i j =
        (if (i ∈ c.1 ↔ j ∈ c.1) then 0 else (c.2 : ℤ)) + dist l i j := by simp [dist]
    rw [he,parity_insert (by simp [h])]
    have hj : ({j} ∩ c.1).card = if j ∈ c.1 then 1 else 0 := by
      simpa using parity_insert (x := j) (s := ∅) (by simp) c.1
    rw [hj]
    by_cases hi : i ∈ c.1 <;> by_cases hj : j ∈ c.1 <;> simp [hi,hj]

end CutList

/-- Physical exchange coordinates at a current origin. -/
structure Chart (T I K : Type) where
  mat : Mat (Axes T I) K
  live : Finset T
  fee : I → ℤ
  price : T → ℤ

namespace Chart

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  (S : Chart T I K)

def valid (t : Finset T) (d : Finset I) :=
  t ⊆ S.live ∧ Reg S.mat (axes t d)

def gap (t : Finset T) (d : Finset I) : ℤ :=
  (∑ i ∈ d, S.fee i) - ∑ x ∈ t, S.price x

def tight (t : Finset T) (d : Finset I) :=
  S.valid t d ∧ S.gap t d = 0

def lower (L : CutList T) :=
  ∀ t d, S.valid t d → CutList.tax L t ≤ S.gap t d

def nonneg := ∀ t d, S.valid t d → 0 ≤ S.gap t d

def stopped := ∀ t d, S.tight t d → t.card ≠ 2

def priceUp (δ : T → ℤ) : Chart T I K :=
  {S with price := fun x => S.price x + δ x}

variable {S} {t u : Finset T} {d e : Finset I} {L : CutList T}

omit [DecidableEq I] in
theorem lower.nonneg (h : S.lower L) : S.nonneg :=
  fun t d v => (CutList.tax_nn L t).trans (h t d v)

omit [DecidableEq I] in
theorem lower.zero (h : S.lower L) (v : S.tight t d) : CutList.tax L t = 0 :=
  le_antisymm ((h t d v.1).trans v.2.le) (CutList.tax_nn L t)

omit [DecidableEq T] [DecidableEq I] in
theorem tight_empty (S : Chart T I K) : S.tight ∅ ∅ := by
  simp [tight,valid,gap]

omit [Fintype T] [Fintype I] [Field K] in
theorem gap_add (S : Chart T I K) (ht : Disjoint t u) (hd : Disjoint d e) :
    S.gap (t ∪ u) (d ∪ e) = S.gap t d + S.gap u e := by
  rw [gap, sum_union hd, sum_union ht,gap,gap]
  omega

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K] in
theorem gap_up (S : Chart T I K) (δ : T → ℤ) (t : Finset T) (d : Finset I) :
    (S.priceUp δ).gap t d = S.gap t d - ∑ x ∈ t, δ x := by
  simp only [gap,priceUp,sum_add_distrib]
  omega


/-- (I2) follows from the zero-terminal inequalities and (I3). -/
theorem lower_of_pairs (a : Alt S.mat)
    (idle : ∀ f, S.valid ∅ f → 0 ≤ S.gap ∅ f)
    (pairs : ∀ i j : T, i ≠ j → ∀ f, S.valid {i,j} f →
      CutList.dist L i j ≤ S.gap {i,j} f) : S.lower L := by
  rintro t d ⟨live,reg⟩
  refine refine_axes a reg (P := fun u e => CutList.tax L u ≤ S.gap u e) ?_ ?_
  · intro v hv f _ r k
    rcases k with k|k
    · rw [card_eq_zero.mp k] at r ⊢
      rw [CutList.tax_empty]
      exact idle f ⟨empty_subset _,r⟩
    · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp k
      rw [CutList.tax_pair _ ne]
      exact pairs i j ne f ⟨hv.trans live,r⟩
  · intro v w f g dv df hv hw
    have h := CutList.tax_subadd L v w
    rw [xor_union dv] at h
    rw [S.gap_add dv df]
    omega

/-- Simultaneous numeric price motion. The two tests charge the
increment at both ends. There is no condition on larger exchanges. -/
theorem lower.move (h : S.lower L) (a : Alt S.mat) (δ : T → ℤ) (L' : CutList T)
    (safe : ∀ i j : T, i ≠ j → ∀ f, S.valid {i,j} f →
      δ i + δ j + CutList.dist L' i j ≤ S.gap {i,j} f) :
    (S.priceUp δ).lower L' := by
  refine lower_of_pairs a ?_ ?_
  · intro f valid
    rw [gap_up,sum_empty,sub_zero]
    exact h.nonneg _ _ valid
  · intro i j ne f v
    rw [gap_up,sum_pair ne]
    have := safe i j ne f v
    omega

/-- In a tight exchange all pieces supplied by the refinement are
tight. No assertion of feasibility for arbitrary unions is needed. -/
theorem tight.induction (h : S.tight t d) (a : Alt S.mat) (nn : S.nonneg)
    {P : Finset T → Finset I → Prop}
    (leaf : ∀ u ⊆ t, ∀ e ⊆ d, S.tight u e → u.card = 0 ∨ u.card = 2 → P u e)
    (merge : ∀ v w f g, Disjoint v w → Disjoint f g → P v f → P w g → P (v ∪ w) (f ∪ g)) :
    P t d := by
  have pp : 0 ≤ S.gap t d ∧ (S.gap t d = 0 → P t d) := by
    refine refine_axes a h.1.2 (P := fun u e => 0 ≤ S.gap u e ∧ (S.gap u e = 0 → P u e))
      ?_ ?_
    · intro u hu e he reg k
      have v : S.valid u e := ⟨hu.trans h.1.1,reg⟩
      exact ⟨nn _ _ v,fun z => leaf _ hu _ he ⟨v,z⟩ k⟩
    · rintro v w f g dv df ⟨nv,hv⟩ ⟨nw,hw⟩
      rw [S.gap_add dv df]
      exact ⟨by omega,fun z => merge _ _ _ _ dv df (hv (by omega)) (hw (by omega))⟩
  exact pp.2 h.2

theorem stopped.empty (ex : S.stopped) (a : Alt S.mat) (nn : S.nonneg)
    (h : S.tight t d) : t = ∅ := by
  refine h.induction a nn (P := fun u _ => u = ∅) ?_ ?_
  · intro v _ f _ hv k
    exact card_eq_zero.mp (k.resolve_right (ex _ _ hv))
  · rintro v w _ _ _ _ rfl rfl; simp

end Chart
end FastLDMI
