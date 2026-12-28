import GMP.Hues.Span

/-!
# Stable bin identifiers

Each nonempty private class uses the one-based index of its last row
in the input. Zero is the common identifier of absent classes.
Every identifier is bounded by the number of rows.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels

abbrev Book := Data × Sparse

def label (z : Book × ℕ) := z.1.2.value (indexAt (z.1.1,z.2))

structure Indexed (a : Data) (n : ℕ) (s : Sparse) : Prop where
  present : ∀ i < n, s.value (indexAt (a,i)) ≠ 0
  represented : ∀ j, s.value j ≠ 0 → ∃ i < n, s.value j = i+1 ∧ indexAt (a,i) = j

variable {a : Data} {n i j : ℕ} {s : Sparse}

theorem Indexed.bound (ok : Indexed a n s) (j : ℕ) : s.value j < n+1 := by
  by_cases e : s.value j = 0
  · omega
  obtain ⟨_,_,_,_⟩ := ok.represented j e
  omega

theorem Indexed.test (ok : Indexed a n s) (hi : i < n) (y : Header) :
    label ((a,s),i) = s.value (address y) ↔ headAt (a,i) = y := by
  constructor
  · intro eq
    change s.value (indexAt (a,i)) = _ at eq
    obtain ⟨j,_,hj,ej⟩ := ok.represented _ (ok.present i hi)
    obtain ⟨k,_,hk,ek⟩ := ok.represented (address y) (eq ▸ ok.present i hi)
    have : j = k := by omega
    subst k
    exact injective (ej.symm.trans ek)
  · intro eq
    exact congrArg s.value (congrArg address eq)

def stamp (z : ℕ × Book) : Run Book :=
  Cost.bind (indexCode.run (z.2.1,z.1)) fun j =>
  Cost.bind (Cost.add z.1 1) fun slot =>
  frame Sparse.setAt (z.2.1,z.2.2,j,slot)

def register (z : Data × ℕ) : Run Book :=
  Cost.bind (frame Sparse.reserve z) fun y =>
  Cost.bind (Cost.size y.1) fun n => Commit.bounded stamp (n,y)

def build (a : Data) : Run Book := Cost.bind (measure a) register

theorem stamp_checked : Checked Bit stamp := by
  certify_cost [indexCode.check,Sparse.setAt_checked (F := Bit)]

theorem register_checked : Checked Bit register := by
  certify_cost [Sparse.reserve_checked (F := Bit),Commit.bounded_checked stamp_checked]

theorem build_checked : Checked Bit build := by
  certify_cost [measure_checked,register_checked]

theorem Indexed.insert (ok : Indexed a i s) (below : indexAt (a,i) < s.size) :
    Indexed a (i+1) (Sparse.setAt (s,indexAt (a,i),i+1)).1 := by
  constructor
  · intro j hj
    rw [Sparse.value_setAt below]
    split
    · exact Nat.succ_ne_zero i
    · rename_i ne
      exact ok.present _ (lt_of_le_of_ne (Nat.le_of_lt_succ hj)
        (fun h => ne (by rw [h])))
  · intro j
    rw [Sparse.value_setAt below]
    split
    · exact fun _ => ⟨i,Nat.lt_succ_self _,rfl,by assumption⟩
    · intro nonzero
      obtain ⟨k,hk,eq,good⟩ := ok.represented j nonzero
      exact ⟨k,Nat.lt_succ_of_lt hk,eq,good⟩

theorem register_spec : ∃ c, ∀ a : Data, ∀ b, Covers a a.size b →
    let z := register (a,b)
    z.1.1 = a ∧ Indexed a a.size z.1.2 ∧ z.2 ≤ c*(a.size+1) := by
  obtain ⟨d,bd⟩ := indexCode.bounded
  refine ⟨d+56,?_⟩
  intro a b range
  let P := fun i (z : Book) => z.1 = a ∧ z.2.size = b ∧ Indexed a i z.2
  have init : P 0 (a,(Sparse.reserve b).1) := by
    exact ⟨rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ ne => False.elim (ne rfl)⟩
  have move : ∀ i < a.size, ∀ y, P i y → P (i+1) (stamp (i,y)).1 ∧
      (stamp (i,y)).2 ≤ d+44 := by
    rintro i hi ⟨a',s⟩ ⟨eq,size,ok⟩
    change a' = a at eq
    change s.size = b at size
    change Indexed a i s at ok
    subst a'
    have below : indexAt (a,i) < s.size := by rw [size]; exact range i hi
    have fee := bd (a,i)
    simp only [P,stamp,Cost.bind,Cost.add,indexCode.value,frame,
      Sparse.cost_setAt below,Sparse.size_setAt]
    exact ⟨⟨trivial,size,ok.insert below⟩,by omega⟩
  obtain ⟨⟨eq,_,ok⟩,bill⟩ := pass_spec P init move
  refine ⟨eq,ok,?_⟩
  simp only [register,Cost.bind,frame,Sparse.reserve_cost,Cost.size]
  rw [Nat.mul_comm (d+56),Nat.add_mul,Nat.one_mul,Nat.mul_add]
  simp only [Nat.mul_add] at bill
  omega

theorem build_spec : ∃ c, ∀ a : Data,
    let z := build a
    z.1.1 = a ∧ Indexed a a.size z.1.2 ∧ z.2 ≤ c*(a.size+1) := by
  obtain ⟨x,hx⟩ := measure_spec
  obtain ⟨y,hy⟩ := register_spec
  refine ⟨x+y+1,?_⟩
  intro a
  obtain ⟨eq,range,c⟩ := hx a
  obtain ⟨same,ok,d⟩ := hy a _ range
  have e : (measure a).1 = (a,(measure a).1.2) := Prod.ext eq rfl
  simp only [build,Cost.bind,Nat.add_mul,Nat.one_mul]
  rw [e]
  exact ⟨same,ok,by omega⟩

end GMP.Hues.Private
