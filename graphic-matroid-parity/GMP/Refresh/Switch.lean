import GMP.Graphic.Pivot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Principal exchange with named coordinates

The theorem for two possibly overlapping probe supports follows from
a characterization of principal pivoting as interchanging the input
and output coordinates indexed by the same set. No ordering of that
set is required. In particular the two sides of an exchange need not
be identified by a choice of pairing.
-/

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

def restrict (U : Finset V) (s : Vec V) : Vec ↥U := fun i => s i

def inject (U : Finset V) (s : Vec ↥U) : Vec V :=
  fun i => if h : i ∈ U then s ⟨i,h⟩ else 0

/-- Replace the coordinates on U. -/
def mix (U : Finset V) (s h : Vec V) : Vec V := fun i => if i ∈ U then h i else s i

def Swaps (K L : Mat V V) (U : Finset V) :=
  ∀ t : Vec V, L *ᵥ mix U t (K *ᵥ t) = mix U (K *ᵥ t) t

def probe (K : Mat V V) (U : Finset V) (s h : Vec V) : Vec ↥U :=
  restrict U (K *ᵥ s) + restrict U h

def block (K : Mat V V) (U : Finset V) : Mat ↥U ↥U := K.submatrix Subtype.val Subtype.val

theorem dot_inject (U : Finset V) (s : Vec V) (r : Vec ↥U) :
    s ⬝ᵥ inject U r = restrict U s ⬝ᵥ r := by
  rw [dotProduct, ← sum_subset (subset_univ U : U ⊆ univ) (by
    intro x _ h
    simp [inject,h]),sum_subtype U (p := (· ∈ U)) (fun _ => Iff.rfl)]
  exact sum_congr rfl (fun i _ => by simp [inject,restrict,i.property])

theorem multiply_inject (K : Mat V V) (U : Finset V) (r : Vec ↥U) :
    restrict U (K *ᵥ inject U r) = block K U *ᵥ r := by
  funext i
  exact dot_inject U (K i) r

omit [Fintype V] in
@[simp] theorem restrict_mix (U : Finset V) (s h : Vec V) : restrict U (mix U s h) = restrict U h := by
  funext i
  simp [restrict,mix,i.property]

omit [Fintype V] in
theorem mixed (U : Finset V) (s h : Vec V) :
    mix U s h = s + inject U (restrict U s + restrict U h) := by
  funext i
  by_cases hi : i ∈ U
  · simp [mix,inject,hi,restrict,← add_assoc,CharTwo.add_self_eq_zero]
  simp [mix,inject,hi]

theorem dot_mix (U : Finset V) (s h a b : Vec V) :
    mix U s h ⬝ᵥ mix U a b =
      s ⬝ᵥ a + restrict U s ⬝ᵥ restrict U a + restrict U h ⬝ᵥ restrict U b := by
  rw [mixed U s h,add_dotProduct,dotProduct_comm (inject U _),dot_inject,restrict_mix,
    dotProduct_add, mixed U a b, dotProduct_add, dot_inject, dotProduct_add]
  rw [dotProduct_comm (restrict U b) (restrict U s),
    dotProduct_comm (restrict U b) (restrict U h)]
  exact (by decide : ∀ x y z w : Bit, x + (y + z) + (z + w) = x + y + w) _ _ _ _

end GMP.Refresh
