import FastLDMI.Arms.StarPoint

/-! # Localized pairs of columns at selected labels -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms
open Polar Polar.Bundle

variable {V G L K : Type} [Fintype V] [DecidableEq V] [Fintype G]
    [DecidableEq G] [Field K] [Fintype L] {g : V → G} {h : Heads g} {b : L → G}

structure Panel (h : Heads g) (b : L → G) (K : Type) where
  column : ∀ x, Part g (b x) → K

namespace Panel
variable (C : Panel h b K) (d : Finset L) (p : ∀ i, Ports h K i)

def pair : Matrix (L ⊕ L) V K :=
  Matrix.of (Sum.elim (fun x => loneV g (b x) (Star.unitVec K (h (b x))))
    (fun x => loneV g (b x) (C.column x)))

structure Ready : Prop where
  unique : ∀ x ∈ d, ∀ y ∈ d, b x = b y → x = y
  busy : ∀ x ∈ d, (p (b x)).vec (h (b x)) = 0 ∧ C.column x = (p (b x)).vec
  idle : ∀ i, (∀ x ∈ d, b x ≠ i) → (p i).vec = Star.unitVec K (h i)

variable {C d p} {x y : L} {v : L ⊕ L → K}

omit [Fintype G] [Fintype V] [Fintype L] in
theorem different {i : G} (u : Part g i) (n : b x ≠ i) :
    C.pair (inl x) u.val = 0 ∧ C.pair (inr x) u.val = 0 := by
  change loneV _ _ _ u.val = 0 ∧ loneV _ _ _ u.val = 0
  have ne : g u.val ≠ b x := fun a => n (a.symm.trans u.property)
  simp [loneV,ne]

omit [Fintype G] [Fintype V] [Fintype L] in
theorem absent {i : G} (u : Part g i) (m : Supp (d.disjSum d) v)
    (n : x ∈ d → b x ≠ i) :
    v (inl x) * C.pair (inl x) u.val = 0 ∧ v (inr x) * C.pair (inr x) u.val = 0 := by
  by_cases r : x ∈ d
  · obtain ⟨c,f⟩ := different (C := C) u (n r)
    rw [c,f,mul_zero,mul_zero]
    trivial
  rw [m (inl x) (by simpa),m (inr x) (by simpa),zero_mul,zero_mul]
  trivial

omit [Fintype G] [Fintype V] in
theorem local_idle {i : G} (m : Supp (d.disjSum d) v) (n : ∀ x ∈ d, b x ≠ i) :
    atV g i (v ᵥ* C.pair) = 0 := by
  ext u
  change (v ᵥ* C.pair) u.val = 0
  rw [vecMul,dotProduct,Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (sum_eq_zero fun x _ => (absent u m (n x)).1)
    (sum_eq_zero fun x _ => (absent u m (n x)).2)).trans (zero_add _)

omit [Fintype G] in
theorem Ready.local_busy (r : C.Ready d p)
    (m : Supp (d.disjSum d) v) (n : x ∈ d) :
    atV g (b x) (v ᵥ* C.pair) = v (inl x) • Star.unitVec K (h (b x)) +
      v (inr x) • (p (b x)).vec := by
  classical
  ext u
  have no (y : L) (a : y ≠ x) : y ∈ d → b y ≠ b x :=
    fun k z => a (r.unique y k x n z)
  change (v ᵥ* C.pair) u.val = _
  rw [vecMul,dotProduct,Fintype.sum_sum_type,sum_eq_single x,
    sum_eq_single (s := univ) (a := x)]
  · change v (inl x) * atV g (b x) (loneV g (b x) (Star.unitVec K (h (b x)))) u +
      v (inr x) * atV g (b x) (loneV g (b x) (C.column x)) u = _
    rw [atV_lone,atV_lone,(r.busy x n).2]
    rfl
  · intro y _ a; exact (absent u m (no y a)).2
  · simp
  · intro y _ a; exact (absent u m (no y a)).1
  simp

end Panel
end FastLDMI.Arms
