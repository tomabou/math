import FastLDMI.Material.Layout

/-!
# Two serialized groups realize a simultaneous basis update

The first group copies each source column to a distinct blank axis.
The second reads just those axes. The intermediate table includes
all interactions among the copies, as required by a congruence.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {b : Layout m n} {f : Fin k → Fin n} {g : Fin k → Fin m}
  {R : Rect K k m} {L : Sq K m}

def units (K : Type) [Field K] (f : Fin k → Fin n) : Rect K k n :=
  of fun i => Star.unitVec K (f i)

def copied (K : Type) [Field K] (b : Layout m n) (f : Fin k → Fin n)
    (g : Fin k → Fin m) :=
  spread (b.pos ∘ g) (units K f)

def lifted (b : Layout m n) (R : Rect K k m) : Rect K k n := of fun i => b.extend (R i)

def combined (b : Layout m n) (f : Fin k → Fin n) (g : Fin k → Fin m)
    (R : Rect K k m) := copied K b f g * spread f (lifted b R)

namespace Slot
variable (w : Slot b f)
include w

theorem front (K : Type) [Field K] (g : Fin k → Fin m) :
    Parallel (b.pos ∘ g) (units K f) := by
  intro i j; simp [units,w.separate]

theorem back (R : Rect K k m) : Parallel f (lifted b R) :=
  fun i j => w.erase (R i) j

theorem copy_at (A : Sq K n) (g : Fin k → Fin m) (i : Fin n) (j : Fin k) :
    (A * copied K b f g) i (f j) = A i (f j) + A i (b.pos (g j)) := by
  rw [copied,(w.front K g).right]
  rw [sum_eq_single j]
  · simp [units]
  · intro t _ ne; simp [units,w.unique.ne ne]
  · simp

theorem copy_core (A : Sq K n) (g : Fin k → Fin m) (i : Fin n) (j : Fin m) :
    (A * copied K b f g) i (b.pos j) = A i (b.pos j) :=
  (w.front K g).unchanged _ _ _ (fun t => by simp [units,w.separate])

theorem right (a : Effect g R L) (z : ∀ i t, A i (f t) = 0) (i : Fin n) (j : Fin m) :
    (A * combined b f g R) i (b.pos j) = ((A i ∘ b.pos) ᵥ* L) j := by
  rw [combined,← Matrix.mul_assoc,(w.back R).right,w.copy_core,a]
  simp only [w.copy_at,z,zero_add,lifted,of_apply,w.layout.extend,Function.comp_apply]

theorem spare (A : Sq K n) (g : Fin k → Fin m) (R : Rect K k m)
    (i j : Fin n) (a : b.atIndex j = none) (e : ∀ t, f t ≠ j) :
    (A * combined b f g R) i j = A i j := by
  rw [combined,← Matrix.mul_assoc,(w.back R).unchanged _ _ _ (by
    intro t; simp [lifted,Layout.extend,a])]
  exact (w.front K g).unchanged _ _ _ (fun t => by simp [units,e])

theorem core (a : Effect g R L) (z : BlankAt A f) :
    b.core ((combined b f g R)ᵀ * A * combined b f g R) = Lᵀ * b.core A * L := by
  let V := combined b f g R
  have u : ∀ i t, (Vᵀ * A) i (f t) = 0 := by
    intro i t
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    rw [(z t j).1,mul_zero]
  have h : ∀ i t, Aᵀ i (f t) = 0 := fun i t => (z t i).2
  have c (i : Fin m) : (Vᵀ * A) (b.pos i) ∘ b.pos = (Lᵀ * b.core A) i := by
    ext j
    change (Vᵀ * A)ᵀ (b.pos j) (b.pos i) = (Lᵀ * b.core A)ᵀ j i
    rw [transpose_mul,transpose_transpose,transpose_mul,transpose_transpose]
    exact w.right a h _ _
  ext i j
  change (Vᵀ * A * V) (b.pos i) (b.pos j) = _
  rw [show (Vᵀ * A * V) (b.pos i) (b.pos j) = _ from w.right a u _ _,c]
  rfl

end Slot
end
end FastLDMI.Material
