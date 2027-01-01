import FastLDMI.HI.Space
import LDMI.Border

/-!
# The auxiliary pair update

Inserting a pair is a bordered principal pivot. The pivot is used in the
proof. The implementation needs only the two new rows and the old inner
rows whose coefficient in the correction is nonzero. The final identities
identify these sparse writes with the full mathematical table.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {U K : Type} [DecidableEq U] [Field K]

def inside (A : Mat U K) (H : Finset U) (c : U) (i : U) :=
  if i ∈ H then -A c i else 0

def outside (A : Mat U K) (H : Finset U) (c g : U) (i : U) :=
  if i ∈ H then 0 else A g i / A c g

def beforePivot (A : Mat U K) (H : Finset U) (b r c g : U) :=
  border A b r (inside A H c) (outside A H c g) (-1)

def insertPair (A : Mat U K) (H : Finset U) (b r c g : U) :=
  pivot (beforePivot A H b r c g) b r

variable {A : Mat U K} {H : Finset U} {b r c g i j : U}

structure Insertion (A : Mat U K) (H : Finset U) (b r c g : U) : Prop where
  alt : Alt A
  distinct : b ≠ r
  cross : Edge A c g
  inner : g ∈ H
  outer : c ∉ H

namespace Insertion
variable (h : Insertion A H b r c g)
include h

theorem before_alt : Alt (beforePivot A H b r c g) :=
  h.alt.border h.distinct ..

theorem before_contact : beforePivot A H b r c g b r = -1 :=
  border_bt h.distinct

theorem before_edge : Edge (beforePivot A H b r c g) b r := by
  rw [Edge,h.before_contact]
  exact neg_ne_zero.mpr one_ne_zero

theorem after_alt : Alt (insertPair A H b r c g) := h.before_alt.pivot b r

theorem bt : insertPair A H b r c g b r = 1 := by
  rw [insertPair,pivot_bt h.before_alt h.before_edge,h.before_contact]
  simp

theorem bud_row (ib : i ≠ b) (ir : i ≠ r) :
    insertPair A H b r c g b i = if i ∈ H then 0 else -A g i / A c g := by
  rw [insertPair,pivot_b h.before_alt h.before_edge ib ir,h.before_contact,
    beforePivot,border_t h.distinct ib ir,outside]
  split <;> simp [div_neg,neg_div]

theorem tip_row (ib : i ≠ b) (ir : i ≠ r) :
    insertPair A H b r c g r i = if i ∈ H then -A c i else 0 := by
  rw [insertPair,pivot_t h.before_alt h.before_edge ib ir,h.before_contact,
    beforePivot,border_b ib ir,inside]
  split <;> simp [div_neg]

theorem old (ib : i ≠ b) (ir : i ≠ r) (jb : j ≠ b) (jr : j ≠ r) :
    insertPair A H b r c g i j =
      A i j + inside A H c i * outside A H c g j - outside A H c g i * inside A H c j := by
  rw [insertPair,pivot_old h.before_alt ib ir jb jr,h.before_contact,
    beforePivot,border_old h.alt ib ir jb jr,border_b ib ir,border_b jb jr,
    border_t h.distinct ib ir,border_t h.distinct jb jr]
  simp [div_neg]
  ring

theorem unchanged (ib : i ≠ b) (ir : i ≠ r) (jb : j ≠ b) (jr : j ≠ r)
    (eq : i ∈ H ↔ j ∈ H) : insertPair A H b r c g i j = A i j := by
  rw [h.old ib ir jb jr]
  by_cases s : j ∈ H <;> simp [inside,outside,eq,s]

theorem corrected (ib : i ≠ b) (ir : i ≠ r) (jb : j ≠ b) (jr : j ≠ r)
    (hi : i ∈ H) (hj : j ∉ H) :
    insertPair A H b r c g i j = A i j - A c i * A g j / A c g := by
  rw [h.old ib ir jb jr]
  simp [inside,outside,hi,hj]
  ring

theorem removed (cb : c ≠ b) (cr : c ≠ r) (ib : i ≠ b) (ir : i ≠ r)
    (hi : i ∈ H) : insertPair A H b r c g i c = 0 := by
  rw [h.corrected ib ir cb cr hi h.outer,h.alt.skew g c,h.alt.skew c i]
  rw [neg_mul_neg,mul_div_cancel_right₀ _ h.cross,sub_self]

theorem retired (gb : g ≠ b) (gr : g ≠ r) (ib : i ≠ b) (ir : i ≠ r)
    (hi : i ∉ H) : insertPair A H b r c g g i = 0 := by
  rw [h.corrected gb gr ib ir h.inner hi,mul_div_cancel_left₀ _ h.cross,sub_self]

theorem parent (cb : c ≠ b) (cr : c ≠ r) :
    insertPair A H b r c g b c = 1 := by
  rw [h.bud_row cb cr,if_neg h.outer,h.alt.skew g c,neg_neg,div_self h.cross]

theorem fixed (ib : i ≠ b) (ir : i ≠ r) (jb : j ≠ b) (jr : j ≠ r)
    (ii : i ∈ H → A c i = 0) (ij : j ∈ H → A c j = 0) :
    insertPair A H b r c g i j = A i j := by
  have a : inside A H c i = 0 := by unfold inside; split <;> simp_all only [neg_zero]
  have z : inside A H c j = 0 := by unfold inside; split <;> simp_all only [neg_zero]
  rw [h.old ib ir jb jr,a,z]
  simp

theorem minor [Fintype U] (s : Finset U) (hb : b ∉ s) (hr : r ∉ s) :
    Reg (insertPair A H b r c g) (insert b (insert r s)) ↔ Reg A s := by
  have e : ({b,r} : Finset U) ∆ insert b (insert r s) = s := by ext; grind
  rw [insertPair,(pivot_correct h.before_alt h.before_edge).reg h.before_alt h.after_alt,e]
  apply reg_congr
  intro i hi j hj
  exact border_old h.alt (by grind) (by grind) (by grind) (by grind)

end Insertion

theorem Same.insert {T I R : Type} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {M : Mat (Axes T I) K} {B : Mat (V T I R) K} {a : Finset R}
    {j : R} {L : Finset (V T I R)} {x y : V T I R}
    (s : Same M B a) (h : Insertion B L (bud j) (tip j) x y) (hj : j ∉ a) :
    Same M (insertPair B L (bud j) (tip j) x y) (insert j a) := by
  refine ⟨h.after_alt,fun t d => ?_⟩
  rw [slots_insert,h.minor _ (by simpa) (by simpa),s.reg]

end FastLDMI.HI
