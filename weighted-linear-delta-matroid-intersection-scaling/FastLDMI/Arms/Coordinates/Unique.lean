import FastLDMI.Arms.Coordinates.Pour

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}


variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


omit [Fintype V] [DecidableEq V] [Field K] in
theorem Queue.same {Q : List (Site V K)} (w : Queue M G L a P m)
    (v : Queue M G L a Q b) : P = Q ∧ m = b := by
  induction w generalizing Q b with
  | stop z =>
    cases v with
    | stop => exact ⟨rfl,rfl⟩
    | push t => exact absurd (z.symm.trans t) (by simp)
  | push z _ ih =>
    cases v with
    | stop t => exact absurd (z.symm.trans t) (by simp)
    | push t e =>
      obtain rfl := Option.some.inj (z.symm.trans t)
      obtain ⟨rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl⟩

variable [DecidableEq K]

omit [Fintype V] in
theorem Inspect.same {M U : Report V K (order d s).length}
    (w : Inspect d h B s f M m) (v : Inspect d h B s f U b) : M = U ∧ m = b := by
  cases w with
  | go e =>
    cases v with
    | go k =>
      obtain ⟨rfl,rfl,rfl⟩ := Scan.unique_compute _ e k
      exact ⟨rfl,rfl⟩

omit [Fintype V] in
theorem Pour.same {Q : List (Site V K)} (w : Pour d h B s f P u m)
    (v : Pour d h B s f Q t b) :
    P = Q ∧ u = t ∧ m = b := by
  cases w with
  | order e i =>
    cases v with
    | order k j =>
      obtain ⟨rfl,rfl⟩ := e.same k
      obtain ⟨rfl,rfl⟩ := i.same j
      exact ⟨rfl,rfl,rfl⟩

end FastLDMI.Arms.Coordinates
