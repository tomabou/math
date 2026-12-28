import GMP.Hues.Address
import GMP.Panels.Bounded

/-!
# Computing the range of the sparse class directory
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels

variable {X : Type} {n d : ℕ} {step : ℕ × X → Run X} {x : X}

theorem pass_spec (P : ℕ → X → Prop) (zero : P 0 x)
    (next : ∀ i < n, ∀ a, P i a → P (i+1) (step (i,a)).1 ∧ (step (i,a)).2 ≤ d) :
    let z := Commit.bounded step (n,x)
    P n z.1 ∧ z.2 ≤ 1+n*(d+2) := by
  suffices aux : ∀ k i, i+k=n → ∀ a, P i a →
      let z := Cost.loopFrom (fun j b => step (j,b)) k i a
      P n z.1 ∧ z.2 ≤ 1+k*(d+2) by
    exact aux n 0 (Nat.zero_add _) x zero
  intro k
  induction k with
  | zero =>
    intro i eq a ok
    subst n
    exact ⟨ok,by simp [Cost.loopFrom]⟩
  | succ k ih =>
    intro i eq a ok
    obtain ⟨g,c⟩ := next i (by omega) a ok
    obtain ⟨valid,bill⟩ := ih (i+1) (by omega) _ g
    refine ⟨valid,?_⟩
    rw [loopFrom,Nat.succ_mul]
    dsimp only
    omega

def mark (z : ℕ × Data × ℕ) : Run (Data × ℕ) :=
  Cost.bind (indexCode.run (z.2.1,z.1)) fun a =>
  Cost.bind (Cost.add a 1) fun b =>
  branch (Cost.lt z.2.2 b)
    (fun _ => ret (z.2.1,b))
    (fun _ => ret z.2)

def measure (a : Data) : Run (Data × ℕ) :=
  Cost.bind (Cost.size a) fun n => Commit.bounded mark (n,a,0)

theorem mark_checked : Checked Bit mark := by certify_cost [indexCode.check]

theorem measure_checked : Checked Bit measure := by
  certify_cost [Commit.bounded_checked mark_checked]

def Covers (a : Data) (n b : ℕ) := ∀ i < n, indexAt (a,i) < b

theorem measure_spec : ∃ c, ∀ a : Data,
    let z := measure a
    z.1.1 = a ∧ Covers a a.size z.1.2 ∧ z.2 ≤ c*(a.size+1) := by
  obtain ⟨d,bound⟩ := indexCode.bounded
  refine ⟨d+12,?_⟩
  intro a
  let P := fun i (z : Data × ℕ) => z.1 = a ∧ Covers a i z.2
  have move : ∀ i < a.size, ∀ y, P i y → P (i+1) (mark (i,y)).1 ∧
      (mark (i,y)).2 ≤ d+7 := by
    rintro i _ ⟨s,b⟩ ⟨eq,ok⟩
    change s = a at eq
    change Covers a i b at ok
    subst s
    have cost := bound (a,i)
    simp only [P,mark,Cost.bind,Cost.add,Cost.lt,branch,indexCode.value,decide_eq_true_eq]
    split
    · refine ⟨⟨rfl,?_⟩,by simp only [ret]; omega⟩
      intro j hj
      change indexAt (a,j) < indexAt (a,i)+1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact lt_of_lt_of_le (ok j lt) (by omega)
      · exact Nat.lt_succ_self _
    · refine ⟨⟨rfl,?_⟩,by simp only [ret]; omega⟩
      intro j hj
      change indexAt (a,j) < b
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
      · exact ok j lt
      · omega
  obtain ⟨⟨eq,ok⟩,bill⟩ := pass_spec P (show P 0 (a,0) from ⟨rfl,by intro i hi; omega⟩) move
  refine ⟨eq,ok,?_⟩
  simp only [measure,Cost.bind,Cost.size]
  rw [Nat.mul_comm (d+12),Nat.add_mul,Nat.one_mul,Nat.mul_add]
  simp only [Nat.mul_add] at bill
  omega

end GMP.Hues.Private
