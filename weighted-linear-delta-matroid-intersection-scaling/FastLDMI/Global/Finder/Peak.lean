import FastLDMI.Global.Finder.Progress
import FastLDMI.Global.Finder.Obligation

/-! # Overlap along an uninterrupted copy of one label -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Pressure
open Shadow Inventory
variable {V A : Type} [Fintype V] {i : V} {L C M n : ℕ}

open scoped Classical

structure Test (V : Type) where
  same : V → Prop
  hit : ℕ → V → Prop

variable {e : A → Test V} {xs ys : List A}

def record (e : A → Test V) (L : ℕ) (i : V) (x : A) :=
  if (e x).hit L i then (1:ℕ) else 0

def continuous (e : A → Test V) (xs : List A) (i : V) :=
  ∀ x ∈ xs, (e x).same i

def depth (e : A → Test V) (L : ℕ) (xs : List A) (i : V) :=
  if continuous e xs i then weighted (record e L i) xs else 0

def peak (e : A → Test V) (L : ℕ) (xs : List A) :=
  univ.sup (depth e L xs)

theorem peak_le (p : ∀ i, continuous e xs i → weighted (record e L i) xs ≤ n) :
    peak e L xs ≤ n := by
  refine Finset.sup_le fun i _ => ?_
  rw [depth]; split
  · exact p _ (by assumption)
  exact Nat.zero_le _

theorem read (p : continuous e xs i) : weighted (record e L i) xs ≤ peak e L xs :=
  le_trans (le_of_eq (if_pos p).symm) (le_sup (f:=depth e L xs) (mem_univ i))

theorem valid (e : A → Test V) (L : ℕ) : Peak (peak e L) := by
  constructor
  · intro xs
    refine peak_le fun i w => ?_
    clear w
    induction xs with
    | nil => simp [weighted]
    | cons a xs ih =>
      rw [weighted,List.map_cons,List.sum_cons,List.length_cons]
      unfold weighted at ih
      have : record e L i a ≤ 1 := by unfold record; split <;> omega
      omega
  intro xs ys
  refine peak_le fun i p => ?_
  have x : continuous e xs i := fun a h => p a (List.mem_append_left _ h)
  have y : continuous e ys i := fun a h => p a (List.mem_append_right _ h)
  rw [weighted,List.map_append,List.sum_append]
  exact Nat.add_le_add (read x) (read y)

end Pressure

end
end FastLDMI.Global.Finder
