import FastLDMI.Material.Sparse

/-!
# The temporary stream and separation of later scratch space
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {b : Layout m n} {f : Fin k → Fin n} {g : Fin k → Fin m}
  {R : Rect K k m} {L : Sq K m}

def pair (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (R : Rect K k m) :=
  group (b.pos ∘ g) (units K f) ++ group f (lifted b R)

theorem pair_eq (A : Sq K n) (b : Layout m n) (f : Fin k → Fin n)
    (g : Fin k → Fin m) (R : Rect K k m) :
    execute A (pair b f g R) = (combined b f g R)ᵀ * A * combined b f g R := by
  rw [pair,execute_append,group_eq,group_eq,combined,transpose_mul]
  simp only [copied,Matrix.mul_assoc]

theorem pair_shape (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (R : Rect K k m) :
    (pair b f g R).length = 2*k ∧ taps (pair b f g R) = 2*k ∧
    exceptions (pair b f g R) = 2*k ∧ Bounded (pair b f g R) 0 := by
  refine ⟨?_,?_,?_,(group_bounded _ _).append_zero (group_bounded ..)⟩
  · rw [pair,List.length_append,group_length,group_length,two_mul]
  · rw [pair,taps_append,group_taps,group_taps,two_mul]
  · rw [pair,except_append,group_exception,group_exception,two_mul]

theorem blank_congr {V : Sq K n} {j : Fin n} (h : Blank A j)
    (e : ∀ (G : Sq K n) i, (G*V) i j = G i j) : Blank (Vᵀ * A * V) j := by
  intro i
  constructor
  · rw [e,Matrix.mul_apply]
    exact sum_eq_zero (fun t _ => by rw [(h t).1,mul_zero])
  · change (Vᵀ * A * V)ᵀ i j = _
    rw [transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc,e,Matrix.mul_apply]
    exact sum_eq_zero (fun t _ => by rw [transpose_apply A,(h t).2,mul_zero])

namespace Slot
variable (w : Slot b f)
include w

theorem payload (a : Effect g R L) (z : BlankAt A f) :
    b.core (execute A (pair b f g R)) = Lᵀ * b.core A * L := by
  rw [pair_eq]
  exact w.core a z

theorem remains {j : Fin n} (g : Fin k → Fin m) (R : Rect K k m)
    (u : b.atIndex j = none) (e : ∀ t, f t ≠ j) (z : Blank A j) :
    Blank (execute A (pair b f g R)) j := by
  rw [pair_eq]
  exact blank_congr z (fun G i => w.spare G g R i j u e)

end Slot
end
end FastLDMI.Material
