import Rank2.Internal.Axis
import Rank2.Internal.Guard
import Rank2.Internal.Bundle

/-!
# Moving a maximum minor to a three-element grid

A panel consists of the distinct sites named by an embedding. Within
the panel we test displacements on its own restricted feedback matrix.
The old point need not be defined over the ground field. Each accepted
new coordinate is 0, 1 or a fixed scalar of that field.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Internal.Bridge

variable {K : Type} [Field K] {m k : ℕ} {x y t : Fin m → K}
    {B : Mid m K} {D : Mid k K} {σ : Fin k ↪ Fin m} {α : K}

def Third (α : K) : Prop := α ≠ 0 ∧ α ≠ 1

def Allowed (α z : K) : Prop := z = 0 ∨ z = 1 ∨ z = α

def good (D : Mid k K) (σ : Fin k ↪ Fin m) (x y : Fin m → K) :=
  regular D (scales ((y-x) ∘ σ))

theorem good_start (D : Mid k K) (σ : Fin k ↪ Fin m) (x : Fin m → K) :
    good D σ x x := by
  simp [good,scale_zero,regular]

theorem good_step (i : Fin k) (z : K) :
    good D σ x (Function.update y (σ i) z) ↔
      Polynomial.eval (z-x (σ i)) (denominator D i ((y-x) ∘ σ)) ≠ 0 := by
  have he : (Function.update y (σ i) z - x) ∘ σ =
      Function.update ((y-x) ∘ σ) i (z-x (σ i)) := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [Function.update_of_ne h,Function.update_of_ne (σ.injective.ne h)]
  rw [good,he,den_regular]

theorem third_ok (h : good D σ x y) (ha : Third α) (i : Fin k)
    (h₀ : ¬ good D σ x (Function.update y (σ i) 0))
    (h₁ : ¬ good D σ x (Function.update y (σ i) 1)) :
    good D σ x (Function.update y (σ i) α) := by
  let z : Fin 3 → K := ![0,1,α]
  have hz : Function.Injective z := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [z,ha.1,ha.2,Ne.symm ha.1,Ne.symm ha.2]
  have hi : Function.Injective (fun j => z j - x (σ i)) := fun _ _ e => hz (sub_left_inj.mp e)
  have hu := (good_step (D := D) (σ := σ) (y := y) (x := x) i (y (σ i))).mp
    (by simpa using h)
  obtain ⟨j,hj⟩ := (Guard.of_sample (den_bound _ _ _) hu).choose hi (by decide)
  have hv := (good_step (D := D) (σ := σ) (y := y) (x := x) i (z j)).mpr hj
  fin_cases j
  · exact (h₀ hv).elim
  · exact (h₁ hv).elim
  · exact hv

def center (B : Mid m K) (t x : Fin m → K) :=
  advance B (res B (scales (x-t)))

theorem good_finish (h : regular B (scales (x-t)))
    (hu : good (Bundle.subB σ (center B t x)) σ x y)
    (hv : ∀ j, j ∉ Set.range σ → y j = x j) :
    regular B (scales (y-t)) := by
  have he : Bundle.extend σ ((y-x) ∘ σ) = y-x := by
    funext j
    rw [Bundle.extend]
    by_cases hj : j ∈ Set.range σ
    · obtain ⟨i,rfl⟩ := hj
      simp [σ.injective.eq_iff]
    · have hn : ∀ i, σ i ≠ j := fun i e => hj ⟨i,e⟩
      simp [hn,hv _ hj]
  have hd := (Bundle.regular_iff σ (center B t x) _).mpr hu
  rw [he] at hd
  have he' := ((of_regular h).compose (of_regular hd)).regular
  rwa [← scales_add,show x-t+(y-x) = y-t by abel] at he'

end Rank2.Triple
