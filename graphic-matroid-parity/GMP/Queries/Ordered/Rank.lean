import GMP.Queries.Ordered.Table

/-!
# Lower bounds, including empty ranges and ties

A virtual sentinel indexed by zero has key zero. Real entries
are shifted by one in both position and key. The predecessor
routine then returns exactly the number of keys below the query.
-/

namespace GMP.Queries.Ordered

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour Keys

def shifted (t : Table) (i : ℕ) :=
  branch (Cost.eq i 0) (fun _ => ret 0)
    (fun _ =>
      Cost.bind (Cost.sub i 1) fun j =>
      Cost.bind (get (t,j)) fun r =>
      Cost.add r.1 1)

def lower (t : Table) (q : ℕ) :=
  Cost.bind (Cost.add (count t) 1) fun n =>
  Seek.index (shifted t) n (bits t) q

def rank (t : Table) (q : ℕ) := (lower t q).1

def find (s : Table × ℕ) := keep s (lower s.1 s.2)

theorem shifted_expr : ReadDigit Bit shifted := by
  unfold ReadDigit
  certify_cost [get_expr]

theorem find_checked : Checked Bit find := by
  let E := (Table × ℕ) × ℕ
  have k := Seek.checkedIndex (key := fun z : E => shifted z.1.1)
    (n := Prod.snd) (bits := fun z => bits z.1.1) (q := fun z => z.1.2)
    (shifted_expr.focus (.fst (.fst .arg))) (.snd .arg)
    (by unfold bits; certify_cost) (.snd (.fst .arg))
  exact .bind (.idx .add (.fst (.fst (.fst (.fst .arg)))) (.lit .index 1))
    (.output k (.split .fst .arg))

variable {t : Table} {q i p : ℕ}

theorem shifted_succ (t : Table) (i : ℕ) :
    shifted t (i+1) = (value t i+1,9) := by
  simp [shifted,Cost.eq,branch,Cost.bind,Cost.sub,Cost.add,get_spec,value]

theorem shifted_cost (t : Table) (i : ℕ) : (shifted t i).2 ≤ 9 := by
  cases i with
  | zero => exact (by decide : 2 ≤ 9)
  | succ n => rw [shifted_succ]

theorem Valid.result (a : Valid t) (q : ℕ) :
    rank t q ≤ count t ∧
    (∀ i < count t, i < rank t q ↔ value t i < q) ∧
    (lower t q).2 ≤ 4+bits t*19 := by
  obtain ⟨k,left,right,time⟩ := Seek.index_spec (key := shifted t) (q := q)
    (Nat.succ_pos _) a.width (Nat.zero_le _) (fun i _ => shifted_cost t i)
  change rank t q < count t+1 at k
  change (shifted t (rank t q)).1 ≤ q at left
  change rank t q+1 < count t+1 → q < (shifted t (rank t q+1)).1 at right
  refine ⟨Nat.le_of_lt_succ k,?_,?_⟩
  · intro i hi
    constructor
    · intro lt
      cases e : rank t q with
      | zero => omega
      | succ r =>
        rw [e,shifted_succ] at left
        have le := a.ordered (show i ≤ r by omega) (show r < count t by omega)
        dsimp only at left
        omega
    · intro small
      by_contra! ge
      have r := right (by omega)
      rw [shifted_succ] at r
      have le := a.ordered ge hi
      dsimp only at r
      omega
  · simp only [lower,Cost.bind,Cost.add]
    rw [Nat.succ_eq_add_one] at time
    omega

theorem Valid.bound (a : Valid t) (q : ℕ) : rank t q ≤ count t := (a.result q).1

theorem Valid.lt (a : Valid t) (hi : i < count t) :
    i < rank t q ↔ value t i < q := (a.result q).2.1 _ hi

theorem Valid.cost (a : Valid t) (q : ℕ) : (lower t q).2 ≤ 4+bits t*19 := (a.result q).2.2

theorem Valid.mono (a : Valid t) : Monotone (rank t) := by
  intro x y le
  by_contra! lt
  have small := lt.trans_le (a.bound x)
  exact (lt_irrefl _ ((a.lt small).mpr (lt_of_lt_of_le ((a.lt small).mp lt) le)))

end GMP.Queries.Ordered
