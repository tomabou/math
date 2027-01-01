import FastLDMI.Window.Prefix

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {n : ℕ}
  (p : R.Ready D)

/-! # The old passive test at a new cut -/

def past (R : Roster V K) (D : Data V K) (y : V) : Option V → K
  | none => D.c y
  | some j => -R.edge j y

def now (s : State V K) (D : Data V K) (y : V) (a : Option V) := s.row D a y

def after (s : State V K) (D : Data V K) (y i : V) (t : K) (a : Option V) :=
  now s D y a - t * now s D i a

structure Meter (R : Roster V K) (D : Data V K) (s : State V K)
    (m : ℕ) (y i : V) (t : K) : Prop where
  source : t * D.c i = 0
  cell : ∀ j, Present s.rank m (some j) →
    ∀ l, s.vector j l ≠ 0 →
      D.B l y = (∑ r, R.read r l * R.edge r y) + D.B l i * t

variable {m : ℕ} {y : V} {t : K}

namespace Meter
variable (a : R.Meter D s m y i t) (h : Alt D.B)
include a h

theorem column (l : Present s.rank m (some j)) :
    after s D y i t (some j) =
      ∑ r, s.readout (R.read r) j * (-R.edge r y) := by
  change D.B y ⬝ᵥ s.vector j - t * (D.B i ⬝ᵥ s.vector j) = _
  conv => rhs; arg 2; ext r; rw [State.readout,← State.vector_dot]
  simp only [dotProduct,mul_sum,← sum_sub_distrib,sum_mul]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases u : s.vector j x = 0
  · simp [u]
  rw [h.skew y x,h.skew i x,a.cell j l x u,neg_add,add_mul,neg_mul,sum_mul]
  have w : ∑ r, R.read r x * s.vector j x * -R.edge r y =
      -(∑ r, R.read r x * R.edge r y * s.vector j x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [w]; ring

theorem transport : Transport s.rank m (R.image s) (R.past D y) (after s D y i t) := by
  intro x n
  rw [Fintype.sum_option]
  cases x with
  | none => simp [after,now,State.row,image,past,a.source]
  | some j => simpa only [image,past,zero_mul,add_zero,zero_add] using a.column h n

end Meter

end Roster

end
end FastLDMI.Gliding
