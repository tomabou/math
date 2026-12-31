import Rank2.Fast.Prefix
import Rank2.Fast.Hit

/-! Batch membership in a selected subset of array values. Padding
duplicates existing rows and hence introduces no other roots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Label
variable {x : Fin n → K} {a : Fin n → ℕ} {s : Support n}
open Code

def row (x : K) (s : Bool) (i : Fin 2) : K :=
  if s then (if i.val = 0 then 0-x else 1) else (if i.val = 0 then 1 else 0)

def inputs (hn : 0 < n) (m : ℕ) (x : Fin n → K) (s : Support n) (i : Fin m) :=
  row (x (grow hn i)) (s (grow hn i))

theorem eval_row (x y : K) (s : Bool) :
    (poly (row x s)).eval y = if s then y-x else 1 := by
  cases s <;> simp [eval_poly,value,row,Fin.sum_univ_two]; ring

theorem membership (hn : 0 < n) (hm : n ≤ m) (i : Fin n) :
    (pr (inputs hn m x s)).eval (x i) = 0 ↔ Contains x s i := by
  classical
  rw [pr,eval_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j,_,hj⟩
    rw [inputs,eval_row] at hj
    split at hj
    next he => exact ⟨_,he,(sub_eq_zero.mp hj).symm⟩
    · exact (one_ne_zero hj).elim
  · rintro ⟨j,hj,he⟩
    exact ⟨j.castLE hm,Finset.mem_univ _,by simp [inputs,grow_first,eval_row,hj,he]⟩

abbrev Query (d n : ℕ) := Both (SeriesIn d n) (Mask n)
abbrev Probe (d n : ℕ) := Code (Query d n) (Mask n)

def prepareRow (d : ℕ) (j : Fin n) : Code (Query d n) (Point 2) :=
  .cond (atIdx .snd j) (.tab fun i => if i.val = 0 then
      .sub (.lit false) (atIdx (.seq .fst .snd) j) else .lit true)
    (.tab fun i => .lit (decide (i.val = 0)))

def build (d m : ℕ) (hn : 0 < n) : Code (Query d n) (Source d 2 m) :=
  .pair (.seq .fst .fst) (.tab fun i => prepareRow d (grow hn i))

variable [DecidableEq K] {z : Fin d → K}

theorem row_ok (z : Fin d → K) (s : Support n) (j : Fin n) (hx : Stage.Bounded g h x) :
    Meets ((prepareRow d j).run (height g) ((z,x),s)) (row (x j) (s j)) 15 (h+5) ∧
      Stage.Bounded g (h+5) (row (x j) (s j)) := by
  let a : Query d n K := ((z,x),s)
  have ht : Meets ((atIdx .snd j : Code (Query d n) _).run (height g) a)
      (s j) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh : Cell g (atIdx (.seq .fst .snd) j : Code (Query d n) _) a (x j) 2 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx j⟩
  unfold prepareRow
  rw [show 15 = 2+(1+2*(4+2)) by decide,← Nat.zero_max (h+5)]
  suffices ∀ (y : Bool),
      Meets (((if y then Code.tab (fun i : Fin 2 => if i.val = 0 then
        .sub (.lit false) (atIdx (.seq .fst .snd) j) else .lit true)
        else Code.tab fun i => .lit (decide (i.val = 0))) : Code (Query d n) (Point 2)).run
        (height g) a) (row (x j) y) (2*(4+2)) (h+5) ∧ Stage.Bounded g (h+5) (row (x j) y) from
    ⟨cond_meets ht (this (s j)).1,(this (s j)).2.mono (le_max_right ..)⟩
  intro y
  cases y
  · apply Cell.vector
    intro i
    by_cases hi : i.val = 0
    · simpa [row,hi] using (Cell.one g (A := Query d n) a).relax
        (show 1 ≤ 4 by decide) (show 2 ≤ h+5 by omega)
    · simpa [row,hi] using (Cell.zero g (A := Query d n) a).relax
        (show 1 ≤ 4 by decide) (show 2 ≤ h+5 by omega)
  · apply Cell.vector
    intro i
    simp only [row,↓reduceIte]
    split
    · exact ((Cell.zero _ _).sub hh).relax le_rfl (by omega)
    · exact (Cell.one _ _).relax (by decide) (by omega)

end Label
end Rank2.Fast

