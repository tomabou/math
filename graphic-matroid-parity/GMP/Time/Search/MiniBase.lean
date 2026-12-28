import GMP.Time.Search.MiniActs

/-!
# Relations encoded by the generator addresses
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def dot (x y : ℕ) : Rel := fun i j => i = x ∧ j = y
def less : Rel := fun i j => i < j
def succ : Rel := fun i j => i+1 = j
def idem : Rel := fun i j => i = j
def tr (R : Rel) : Rel := fun i j => R j i
def andR (R S : Rel) : Rel := fun i j => R i j ∧ S i j
def orR (R S : Rel) : Rel := fun i j => R i j ∨ S i j
def subR (R S : Rel) : Rel := fun i j => R i j ∧ ¬S i j
def chain (k : ℕ) (R S : Rel) : Rel := fun i j => ∃ t < k, R i t ∧ S t j

def subfee (k : ℕ) := 40+8*width k
def fee (k : ℕ) := subfee k + k*subfee k

def Works (cmd : Test → Run Bool) (k a b : ℕ) (R : Rel) :=
  ∀ t < width k, ((cmd ((k,a,b),t)).1 = true ↔ flatten k R t) ∧
    (cmd ((k,a,b),t)).2 ≤ fee k

theorem fee_le (k : ℕ) : 40+8*width k ≤ fee k := Nat.le_add_right _ _

variable (k a b : ℕ)

theorem point_works : Works point k a b (dot a b) := by
  intro t _
  simp only [point,Cost.bind,xy_eq,Cost.eq,Cost.conj,flatten,dot,Bool.and_eq_true]
  exact ⟨and_congr decide_eq_true_iff decide_eq_true_iff,by have := fee_le k; omega⟩

theorem earlier_works : Works earlier k a b less := by
  intro t _
  simp only [earlier,Cost.bind,xy_eq,Cost.lt,flatten,less]
  exact ⟨decide_eq_true_iff,by have := fee_le k; omega⟩

theorem next_works : Works next k a b succ := by
  intro t _
  simp only [next,Cost.bind,xy_eq,Cost.add,Cost.eq,flatten,succ]
  exact ⟨decide_eq_true_iff,by have := fee_le k; omega⟩

theorem equal_works : Works equal k a b idem := by
  intro t _
  simp only [equal,Cost.bind,xy_eq,Cost.eq,flatten,idem]
  exact ⟨decide_eq_true_iff,by have := fee_le k; omega⟩

theorem transpose_works : Works transpose k a b (tr (denotes k a)) := by
  intro t ht
  obtain ⟨i,j,_⟩ := coordinates ht
  have lt := cell_lt j i
  have bound := fee_le k
  simp only [transpose,Cost.bind,xy_eq,lin_eq,bit_eq,flatten,tr,denotes]
  exact ⟨trivial,by omega⟩

theorem meet_works : Works meet k a b (andR (denotes k a) (denotes k b)) := by
  intro t ht
  obtain ⟨_,_,eq⟩ := coordinates ht
  have bound := fee_le k
  simp only [meet,Cost.bind,bit_eq,Cost.conj,flatten,andR,denotes,eq,Bool.and_eq_true]
  exact ⟨trivial,by omega⟩

theorem join_works : Works join k a b (orR (denotes k a) (denotes k b)) := by
  intro t ht
  obtain ⟨_,_,eq⟩ := coordinates ht
  have bound := fee_le k
  simp only [join,Cost.bind,bit_eq,Cost.disj,flatten,orR,denotes,eq,Bool.or_eq_true]
  exact ⟨trivial,by omega⟩

theorem minus_works : Works minus k a b (subR (denotes k a) (denotes k b)) := by
  intro t ht
  obtain ⟨_,_,eq⟩ := coordinates ht
  have bound := fee_le k
  simp only [minus,Cost.bind,bit_eq,Cost.neg,Cost.conj,flatten,subR,denotes,eq]
  exact ⟨by simp,by omega⟩

end GMP.Search.Mini

