import GMP.Refresh.Switch
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The graph of the fundamental matrix

The two halves of a vector and its image are precisely a dependence
of the columns and a linear functional on them. This description is
invariant when the basis changes, including for padded zero columns.
-/

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

open Module

variable {W I : Type} [AddCommGroup W] [Module Bit W] [Fintype I]
   {C : V → W} {e : I → V} {b : Basis I Bit W} {onSide : V → Bool}

structure Frame (K : Mat V V) (C : V → W) (onSide : V → Bool)
    (e : I → V) (b : Basis I Bit W) : Prop where
  inj : Function.Injective e
  selected : ∀ x, onSide x = true ↔ x ∈ Set.range e
  basis : ∀ i, C (e i) = b i
  sym : ∀ x y, K x y = K y x
  zero : ∀ {x y}, onSide x = onSide y → K x y = 0
  row : ∀ i x, onSide x = false → K (e i) x = b.coord i (C x)

def Flow (C : V → W) (a : Vec V) := ∑ x, a x • C x = 0

def Cut (C : V → W) (a : Vec V) := ∃ f : W →ₗ[Bit] Bit, ∀ x, f (C x) = a x

def join (onSide : V → Bool) (a d : Vec V) : Vec V := fun x => if onSide x then a x else d x

def Route (C : V → W) (onSide : V → Bool) (a d : Vec V) :=
  Flow C (join onSide d a) ∧ Cut C (join onSide a d)

namespace Frame

variable (h : Frame K C onSide e b)

include h

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem on (i : I) : onSide (e i) = true := (h.selected _).mpr ⟨_,rfl⟩

omit [Fintype V] [Fintype I] in
theorem contribute (a d : Vec V) (i : I) (x : V) :
    b.coord i (join onSide d a x • C x) =
    (if x = e i then d x else 0) + K (e i) x * a x := by
  classical
  rw [map_smul,smul_eq_mul]
  cases s : onSide x with
  | false =>
    have ne : x ≠ e i := fun eq => Bool.noConfusion (s.symm.trans (eq ▸ h.on i))
    simp [ne,join,s,h.row i x s,mul_comm]
  | true =>
    obtain ⟨j,rfl⟩ := (h.selected _).mp s
    rw [h.zero ((h.on i).trans s.symm),h.basis,Basis.coord_apply,Basis.repr_self_apply]
    simp only [join,s,h.inj.eq_iff,ite_true,zero_mul,add_zero]
    split <;> simp

omit [Fintype I] in
theorem flowing (a d : Vec V) :
    Flow C (join onSide d a) ↔ ∀ x, onSide x = true → d x = (K *ᵥ a) x := by
  have partial_sum (i : I) : b.coord i (∑ x, join onSide d a x • C x) =
      d (e i) + (K *ᵥ a) (e i) := by
    rw [map_sum]
    simp only [h.contribute, sum_add_distrib, sum_ite_eq',mem_univ, ite_true]
    rfl
  have zero : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide
  constructor
  · intro p x hx
    obtain ⟨i,rfl⟩ := (h.selected _).mp hx
    rw [← zero,← partial_sum,show ∑ x, join onSide d a x • C x = 0 from p,map_zero]
  · intro p
    apply b.ext_elem
    intro i
    rw [← Basis.coord_apply,← Basis.coord_apply,map_zero,partial_sum,zero]
    exact p _ (h.on _)

end Frame
end GMP.Refresh
