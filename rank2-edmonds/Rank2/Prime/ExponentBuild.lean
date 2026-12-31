import Rank2.Prime.ExponentRead

/-! Materialize all three tapes. Even the sparse coefficient factors are written
entry by entry, within quadratic overhead. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Code Run

variable {n p m k r b w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {y : Primal.Report n p m} {s t : Support m}

def changeCode {A : Wire} (n : ℕ) (q : Line m) (i : Fin (side n m)) : Code A Scalar :=
  .lit (decide (i = number n m (.inl q)))

theorem change_ok {A : Wire} (g : Gauge K) (x : A K) (n : ℕ) (q : Line m)
    (i : Fin (side n m)) :
    Meets ((changeCode n q i).run (height g) x) (change n q i) 1 2 ∧
      height g (change n q i) ≤ 2 := by
  by_cases h : i = number n m (.inl q)
  · simpa only [changeCode,change,h,decide_true,↓reduceIte] using
      (show Meets ((Code.lit true).run (height g) x) 1 1 2 ∧ height g 1 ≤ 2 from
        ⟨⟨rfl,le_rfl,height_one g⟩,height_one g⟩)
  · simpa only [changeCode,change,decide_eq_false h,ite_eq_right h] using
      (show Meets ((Code.lit false).run (height g) x) 0 1 2 ∧ height g 0 ≤ 2 from
        ⟨⟨rfl,le_rfl,height_zero g⟩,height_zero g⟩)

def build (n p m : ℕ) : Code (Source n p m) (Data (side n m) (side p m) m) :=
  .pair
    (.tab fun i => .tab fun j => read ((number n m).symm i) ((number p m).symm j))
    (.pair (.tab fun k => .tab fun i => .tab fun l => changeCode n (k,l) i)
      (.tab fun k => .tab fun l => .tab fun j => changeCode p (k,l) j))

def buildW (n p m : ℕ) :=
  side n m * (side p m * (12+2) + 2) +
    (m * (side n m * (2 * (1+2) + 2) + 2) + m * (2 * (side p m * (1+2) + 2) + 2))

theorem build_ok (ha : InputBound g b a) (y : Primal.Report n p m) :
    Meets ((build n p m).run (height g) (a,y)) (input a y) (buildW n p m) (b+5) := by
  let z : Source n p m K := (a,y)
  have hc := Code.tab_meets fun i => Code.tab_meets fun j =>
    (read_ok ha y ((number n m).symm i) ((number p m).symm j)).1
  have hu := Code.tab_meets fun k : Fin m => Code.tab_meets fun i =>
    Code.tab_meets fun l => (change_ok g z n (k,l) i).1
  have hv := Code.tab_meets fun k : Fin m => Code.tab_meets fun l =>
    Code.tab_meets fun j => (change_ok g z p (k,l) j).1
  have h := Code.pair_meets hc (Code.pair_meets hu hv)
  rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    max_self,max_eq_left (show 2 ≤ b+5 by omega)] at h
  exact h

theorem build_bounded (ha : InputBound g b a) (y : Primal.Report n p m) :
    InputBound g (b+5) (input a y) := by
  let z : Source n p m K := (a,y)
  exact ⟨fun i j => (read_ok ha y ((number n m).symm i) ((number p m).symm j)).2,
    fun i q => (change_ok g z n q i).2.trans (by omega),
    fun q j => (change_ok g z p q j).2.trans (by omega)⟩

end Rank2.Exponent

