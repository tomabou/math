import NR53.FastElimination
import NR53.Generated
import NR53.Argmax

/-! Maximum-weight pivoting in a rectangular array. The support
constraint is maintained by the same block eliminations as in P.2. -/
set_option autoImplicit false
namespace NR53.Elim.Priced
open Finset

section
variable {F : Type} [Field F] {n w t : ℕ} {A B : Table F} {v : Mem ℤ}

section

def Ranked (v : Mem ℤ) (n w : ℕ) (A : Table F) :=
  ∀ i < n, ∀ j < w, v (A.1 i) < v j → A.2 i j = 0

variable [DecidableEq F]

def test (a : Mem F) (j : ℕ) := !(decide (a j = 0))

def find (v : Mem ℤ) (w : ℕ) (a : Mem F) :=
  let k := largest (test a) v w
  if test a k then k else w

def oneRow (v : Mem ℤ) (w t : ℕ) (X : Grid F) : Table F :=
  let k := find v w (X 0)
  (fun _ => k,rectangle 1 t (fun _ j => if k < w then X 0 j / X 0 k else X 0 j))

def solve (v : Mem ℤ) (w t : ℕ) : ℕ → Grid F → Table F
  | 0, X => oneRow v w t X
  | d+1, X =>
    let n := 2^d
    let A := solve v w t d X
    let B := solve v w t d (reduce n w t (lower n t X) A)
    unite n w t A B

theorem find_max (v : Mem ℤ) (w : ℕ) (a : Mem F) {i : ℕ} (hi : i < w) (u : a i ≠ 0) :
    v i ≤ v (find v w a) := by
  obtain ⟨h,b⟩ := largest_spec (test a) v w i hi (by simp [test,u])
  simp only [find,h,ite_true]
  exact b

theorem find_spec (v : Mem ℤ) (w : ℕ) (a : Mem F) :
    find v w a = w ∧ (∀ j < w, a j = 0) ∨
      find v w a < w ∧ a (find v w a) ≠ 0 := by
  have e := largest_bound (test a) v w
  by_cases h : find v w a = w
  · left
    refine ⟨h,fun j hj => ?_⟩
    by_contra u
    have z := (largest_spec (test a) v w j hj (by simp [test,u])).1
    simp only [find,z,ite_true] at h
    omega
  · right
    have l : test a (largest (test a) v w) := by
      by_contra z
      exact h (by simp [find,z])
    simp only [find,l,ite_true] at h ⊢
    exact ⟨by omega,by simpa [test] using l⟩

theorem oneRow_spec (v : Mem ℤ) (w t : ℕ) (hw : w ≤ t) (X : Grid F) :
    Same 1 t X (oneRow v w t X).2 ∧ Reduced 1 w (oneRow v w t X) := by
  rcases find_spec v w (X 0) with ⟨e,h⟩ | ⟨e,h⟩
  · constructor
    · intro J _ j hj c
      simp [Relation,oneRow,e,rectangle_in _ (by decide : 0 < 1) (hj _)]
    · constructor
      · simp [oneRow,e]
      · simp [oneRow,e]
      · intro i hi _ j hj
        simp [oneRow,e,hi,lt_of_lt_of_le hj hw,h j hj]
  · constructor
    · intro J _ j hj c
      simp only [Relation,Nat.lt_one_iff,forall_eq,oneRow,e,ite_true,
        rectangle_in _ (by decide : 0 < 1) (hj _)]
      simp only [div_eq_mul_inv,mul_right_comm (X 0 _) (X 0 (find v w (X 0)))⁻¹,
        ← Finset.sum_mul,mul_eq_zero,inv_eq_zero,h,or_false]
    · constructor
      · exact fun _ _ => e.le
      · intro k hk _ i hi
        have hk' : k = 0 := by omega
        have hi' : i = 0 := by omega
        simp [oneRow,e,lt_of_lt_of_le e hw,hi',hk',div_self h]
      · intro i _ he
        exact False.elim (e.ne he)

theorem oneRow_ranked (v : Mem ℤ) (hw : w ≤ t) (X : Grid F) :
    Ranked v 1 w (oneRow v w t X) := by
  intro i hi j hj l
  have z : X 0 j = 0 := by
    by_contra u
    exact not_lt.mpr (find_max v _ _ hj u) l
  simp only [oneRow,rectangle_in _ hi (hj.trans_le hw),z,zero_div,ite_self]

end

/-! A nonzero coefficient in a recovered column only uses a pivot
whose original weight is at least the weight of that column. -/
theorem ranked_unite (hw : w ≤ t) (a : Ranked v n w A) (b : Ranked v n w B) :
    Ranked v (n+n) w (unite n w t A B) := by
  let D := (A.1,reduce n w t A.2 B)
  change Ranked v (n+n) w (stack n t D B)
  apply halves
  · intro i hi j hj l
    rw [(stack_top D B hi t).1] at l
    rw [(stack_top D B hi t).2 _ (hj.trans_le hw)]
    change reduce n w t A.2 B i j = 0
    rw [reduce,rectangle_in _ hi (hj.trans_le hw),a i hi j hj l,dot,zero_sub,neg_eq_zero]
    apply sum_eq_zero
    intro k _
    rw [coeff,rectangle_in _ hi k.isLt]
    split
    next u =>
      by_cases z : v (B.1 k.val) < v j
      · rw [b _ k.isLt _ hj z,mul_zero]
      · rw [a _ hi _ u (lt_of_lt_of_le l (not_lt.mp z)),zero_mul]
    · exact zero_mul _
  · intro i hi j hj l
    rw [(stack_bottom D B hi t).1] at l
    rw [(stack_bottom D B hi t).2 _ (hj.trans_le hw)]
    exact b _ hi _ hj l

theorem solve_spec [DecidableEq F] (v : Mem ℤ) (d : ℕ) (hw : w ≤ t) (X : Grid F) :
    Same (2^d) t X (solve v w t d X).2 ∧ Reduced (2^d) w (solve v w t d X) ∧
      Ranked v (2^d) w (solve v w t d X) := by
  induction d generalizing X with
  | zero =>
    have u := oneRow_spec v w t hw X
    exact ⟨u.1,u.2,oneRow_ranked v hw X⟩
  | succ d ih =>
    let n := 2^d
    let A := solve v w t d X
    let R := reduce n w t (lower n t X) A
    obtain ⟨eq,a,u⟩ := ih X
    obtain ⟨er,b,z⟩ := ih R
    rw [pow_succ,Nat.mul_two,solve]
    refine ⟨same_unite eq er,reduced_unite hw a b ?_,ranked_unite hw u z⟩
    exact fun k hk ha => er.zero (ha.trans_le hw) (reduce_kills _ hw a hk ha)

end

/-! Padding the height preserves the weight certificate on the
original rows, since a zero row stays zero throughout elimination. -/
section
variable {F : Type} [Field F] {d i n w t : ℕ} {X : Grid F}

theorem solve_blank [DecidableEq F] (v : Mem ℤ) (hw : w ≤ t) (hi : i < 2^d)
    (h : ∀ j < t, X i j = 0) :
    ∀ j < t, (solve v w t d X).2 i j = 0 := by
  induction d generalizing i X with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    intro j hj
    rw [solve,oneRow]
    simp only [rectangle_in _ (by decide : 0 < 1) hj,h j hj,zero_div,ite_self]
  | succ d ih =>
    rw [pow_succ,Nat.mul_two] at hi
    let n := 2^d
    let A := solve v w t d X
    let R := reduce n w t (lower n t X) A
    let B := solve v w t d R
    let D := (A.1,reduce n w t A.2 B)
    change ∀ j < t, (stack n t D B).2 i j = 0
    by_cases e : i < n
    · intro j hj
      rw [(stack_top D B e t).2 j hj]
      exact reduce_blank B hw e (ih e h) j hj
    · change i < n+n at hi
      have hk : i-n < n := by omega
      have low : ∀ j < t, lower n t X (i-n) j = 0 := by
        intro j hj
        rw [lower,rectangle_in _ hk hj,Nat.add_sub_of_le (Nat.le_of_not_lt e)]
        exact h j hj
      have red : ∀ j < t, R (i-n) j = 0 := reduce_blank A hw hk low
      have b : ∀ j < t, B.2 (i-n) j = 0 := ih hk red
      intro j hj
      calc
        _ = (stack n t D B).2 (n+(i-n)) j := by rw [Nat.add_sub_of_le (Nat.le_of_not_lt e)]
        _ = _ := ((stack_bottom D B hk t).2 j hj).trans (b j hj)

def eliminate [DecidableEq F] (v : Mem ℤ) (n w t : ℕ) (X : Grid F) :=
  solve v w (t+n) (depth n) (rectangle n t X)

theorem eliminate_spec [DecidableEq F] (v : Mem ℤ) (hw : w ≤ t) (n : ℕ) (X : Grid F) :
    Same n t X (eliminate v n w t X).2 ∧ Reduced n w (eliminate v n w t X) ∧
      Ranked v n w (eliminate v n w t X) := by
  have le : n ≤ 2^depth n := Nat.le_pow_clog (by decide) n
  have ht := hw.trans (Nat.le_add_right t n)
  obtain ⟨a,b,l⟩ := solve_spec v (depth n) ht (rectangle n t X)
  refine ⟨?_,⟨fun i hi => b.limit i (hi.trans_le le),
    fun k hk ha i hi => b.pivot k (hk.trans_le le) ha i (hi.trans_le le),
    fun i hi => b.inactive i (hi.trans_le le)⟩,
    fun i hi => l i (hi.trans_le le)⟩
  intro J _ j hj c
  rw [padded_rel hj,a j (fun k => (hj k).trans_le (Nat.le_add_right t n)) c]
  constructor
  · exact fun h i hi => h i (hi.trans_le le)
  · intro h i hi
    by_cases e : i < n
    · exact h i e
    · have blank : ∀ k < t+n, rectangle n t X i k = 0 := by
        intro k _
        simp [rectangle,tab,e]
      exact sum_eq_zero fun k _ => by
        rw [solve_blank v ht hi blank (j k) ((hj k).trans_le (Nat.le_add_right t n)),zero_mul]

end

end NR53.Elim.Priced
