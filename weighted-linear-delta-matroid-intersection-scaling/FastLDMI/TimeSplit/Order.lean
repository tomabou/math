import FastLDMI.TimeSplit.ZoneCost
import Mathlib.Data.List.Sort

/-!
# Sorting the requested rows

The time split uses arbitrary lists of requests, with repetitions.
A quadratic insertion sort of their indices is enough: an interval
with p requests already has an allowance proportional to n*p.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
variable {a : Fin p → Fin n}

def earlier (a : Fin p → Fin n) (i j : Fin p) := a i ≤ a j

instance (a : Fin p → Fin n) : DecidableRel (earlier a) :=
  fun i j => inferInstanceAs (Decidable (a i ≤ a j))

instance (a : Fin p → Fin n) : Std.Total (earlier a) := ⟨fun _ _ => le_total ..⟩
instance (a : Fin p → Fin n) : IsTrans (Fin p) (earlier a) :=
  ⟨fun _ _ _ h g => le_trans h g⟩

def placeIndex (a : Fin p → Fin n) (i : Fin p) : List (Fin p) → Result (List (Fin p))
  | [] => ⟨[i],1+1+1⟩
  | j::xs =>
    if earlier a i j then ⟨i::j::xs,1+1+1+1+1+1+1+1+1+1⟩
    else
      let z := placeIndex a i xs
      ⟨j::z.value,1+1+1+1+1+1+1+1+z.cost+1+1⟩

def sorting (a : Fin p → Fin n) : List (Fin p) → Result (List (Fin p))
  | [] => ⟨[],1+1⟩
  | i::xs =>
    let y := sorting a xs
    let z := placeIndex a i y.value
    ⟨z.value,1+1+1+y.cost+1+z.cost⟩

theorem placeIndex_spec (a : Fin p → Fin n) (i : Fin p) (xs : List (Fin p)) :
    (placeIndex a i xs).value = List.orderedInsert (earlier a) i xs ∧
      (placeIndex a i xs).cost ≤ 10*xs.length+3 := by
  induction xs with
  | nil => simp [placeIndex]
  | cons j xs ih =>
    by_cases e : earlier a i j <;>
      simp [placeIndex,List.orderedInsert,e,ih.1] <;> omega

theorem sorting_spec (a : Fin p → Fin n) (xs : List (Fin p)) :
    (sorting a xs).value = List.insertionSort (earlier a) xs ∧
      (sorting a xs).cost ≤ 10*xs.length^2+2 := by
  induction xs with
  | nil => simp [sorting]
  | cons i xs ih =>
    simp only [sorting,List.insertionSort_cons,ih.1,List.length_cons]
    obtain ⟨y,w⟩ := placeIndex_spec a i (List.insertionSort (earlier a) xs)
    rw [List.length_insertionSort] at w
    exact ⟨y,by nlinarith [ih.2]⟩

def indices (a : Fin p → Fin n) := (sorting a (List.finRange p)).value

theorem length (a : Fin p → Fin n) : (indices a).length = p := by
  simp [indices,(sorting_spec ..).1]

def order (a : Fin p → Fin n) (i : Fin p) :=
  (indices a).get (Fin.cast (length a).symm i)

theorem monotone (a : Fin p → Fin n) : Monotone (a ∘ order a) := by
  have l : List.Pairwise (earlier a) (indices a) := by
    rw [indices,(sorting_spec ..).1]
    exact List.pairwise_insertionSort _ _
  intro i j h
  rcases h.eq_or_lt with t|t
  · rw [t]
  exact List.pairwise_iff_get.mp l _ _ t

theorem order_inj (a : Fin p → Fin n) : Function.Injective (order a) := by
  have l : (indices a).Nodup := by
    rw [indices,(sorting_spec ..).1]
    exact (List.perm_insertionSort ..).nodup_iff.mpr (List.nodup_finRange _)
  intro i j e
  exact Fin.ext (congrArg (@Fin.val (indices a).length) (List.nodup_iff_injective_get.mp l e))

theorem order_surj (a : Fin p → Fin n) : Function.Surjective (order a) :=
  Finite.surjective_of_injective (order_inj a)

end
end FastLDMI.TimeSplit
