import FastLDMI.ScalingFinal
import FastLDMI.ReductionComplete
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# One representation of integral weight slots

The rational arithmetic in the compulsory-set code represents integers by
denominator-one scalars. The signed solver reads the very same integral
slots. This file proves that this view is unique. The equalities in the
relation are a statement about the two representations of storage, never
tests executed on whole arrays.
-/

namespace FastLDMI.Reduction.Signed
open Scaling
variable {A K T : Type} {m : ℕ}

abbrev Slots (A : Type) (m : ℕ) := A × ℚ × (Fin m → ℚ)

def rational (z : Arg A m) : Slots A m :=
  (z.1,(z.2.1 : ℚ),fun i => (z.2.2 i : ℚ))

theorem rational_injective : Function.Injective (rational (A := A) (m := m)) := by
  rintro ⟨a,u,v⟩ ⟨a',u',v'⟩ h
  simp only [rational, Prod.mk.injEq] at h
  obtain ⟨rfl,h₁,h₂⟩ := h
  have hu : u = u' := Int.cast_injective h₁
  have hv : v = v' := funext (fun i => Int.cast_injective (congrFun h₂ i))
  rw [hu,hv]

def view {B : Type} (r : Task (Arg A m) B) : Task (Slots A m) B :=
  fun a b t => ∃ z, a = rational z ∧ r z b t

theorem view_iff {B : Type} (r : Task (Arg A m) B) (z : Arg A m) (b : B) (t : ℕ) :
    view r (rational z) b t ↔ r z b t := by
  constructor
  · rintro ⟨z', h, run⟩
    have eq := rational_injective h
    exact eq.symm ▸ run
  · exact fun h => ⟨z,rfl,h⟩

/-- Charge initialization of a scalar one, a saved reference and two pair
writes by a closed scaling program. The following sequential move is
charged by the ordinary sequencing rule of the scaling language. -/
def one (A : Type) : Code (fun a : A => ((1 : ℤ),a)) :=
  .pair (.atom (.small 1 (by decide))) (.atom .copy)

def withOne {B : Type} (r : Task (ℚ × A) B) : Task A B :=
  Task.seq (one A).run (fun p => r ((p.1 : ℚ),p.2))

theorem withOne_iff {B : Type} (r : Task (ℚ × A) B) (a : A) (b : B) (t : ℕ) :
    withOne r a b t ↔ ∃ s, r (1,a) b s ∧ t = s + 5 := by
  constructor
  · rintro ⟨p,u,s,⟨rfl,rfl⟩,run,eq⟩
    change  _ = 4 + s + 1 at eq
    exact ⟨s,by simpa only [Int.cast_one] using run,by omega⟩
  · rintro ⟨s,run,eq⟩
    refine ⟨_,_,s,⟨rfl,rfl⟩,?_,?_⟩
    · simpa only [Int.cast_one] using run
    · change _ = 4 + s + 1
      omega

variable [Field K] [Fintype T]

theorem optimal {A : LDMI.Mat (Axes T (Fin m)) K} {c : Fin m → ℤ}
    {q : Fin m → ℚ} {d : Finset (Fin m)} (eq : ∀ i, q i = (c i : ℚ))
    (h : Minimum (Complete A) c d) :
    Padding.Optimal A q d := by
  refine ⟨h.1,fun u hu => ?_⟩
  have k := h.2 u hu
  unfold Scaling.total at k
  simp only [eq, ← Int.cast_sum]
  exact_mod_cast k

end FastLDMI.Reduction.Signed
