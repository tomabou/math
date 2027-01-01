import FastLDMI.Tier.Trial.Pivot

/-! # Geometric and sparsity certificates for the adaptive replay -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Reform
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier TimeSplit
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j H N M u a : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)} {i : Fin k}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {o : Adapt.Output K k m} {U : Sweep.Tables K k m}
  {S₀ T₀ B C ε : ℝ} {g : Kernels}

def items (F : Jobs V K k) (i : Fin k) := (F i).item

abbrev zones (e : V ≃ Fin m) (F : Jobs V K k) := Response.limits e (items F)
abbrev lengths (F : Jobs V K k) := Response.lengths (items F)

def start (e : V ≃ Fin m) (q : V → ℤ) (D : Finset (Fin m)) :=
  flipPrice (q ∘ e.symm) D

section
omit [Fintype V]

omit [Field K] in
theorem zone_at (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k) (j : Fin m) :
    zones e F i j ↔ e.symm j ∈ (F i).item.scope := Response.limits_at e (items F) i j

omit [Field K] in
theorem nested (d : Trial.Ordered F) (e : V ≃ Fin m) : Adapt.Ordered (zones e F) := by
  intro i j h x u v y t
  rw [zone_at] at u v t ⊢
  exact (d i j h _ _ u t).mp v

omit [Field K] in
theorem convex (a : ∀ i, Packed e (F i)) : (zones e F).Convex := by
  intro i x y z d h u v
  rw [zone_at] at u v ⊢
  exact a i _ _ _ d h u v

theorem support (a : Trial.Answers e F X D R) : (zones e F).Support R := by
  intro i j t
  rw [zone_at]
  exact by_contra fun h => t (a.support _ _ h)

omit [Field K] in
theorem frequency (e : V ≃ Fin m) (F : Jobs V K k) (j : Fin m) :
    (Schur.mask fun i => zones e F i j).card =
      ∑ i, if e.symm j ∈ (F i).item.scope then 1 else (0:ℕ) := by
  rw [← sum_filter]
  simp [Schur.mask,items]

end

structure Geometry (e : V ≃ Fin m) (F : Jobs V K k) (H : ℕ) : Prop where
  size : k ≤ m
  ordered : Trial.Ordered F
  packed : ∀ i, Packed e (F i)
  cap : (zones e F).Bounded H

theorem geometry {t : Policy} {x : Traverse.State V K} {v : Store V K} {Y : Bin V K}
    {w : Report V K r.len} {p q a b : ℕ}
    (u : Stream.Output r t v Y a b x w p q)
    (h : Stream.Reach V t H) :
    Geometry w.axis w.events H := by
  refine ⟨?_,(Trial.prepared u).2,u.intervals,?_⟩
  · have z := u.walk.length.trans (Unroll.count_le _)
    exact (Nat.le_of_add_right_le z).trans_eq r.length_eq.symm
  intro j
  rw [frequency,u.records,sum_get w.tape
    (fun s => if w.axis.symm j ∈ s.item.scope then 1 else (0:ℕ))]
  exact Path.height u.walk h _

end
end FastLDMI.Tier.Reform
