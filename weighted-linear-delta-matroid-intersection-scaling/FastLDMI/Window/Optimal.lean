import FastLDMI.Window.Gravity

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] [Field K]
  {r : I → ℕ} {q : J → ℕ} {a : I} {b : J} {n m : ℕ} {x : V → I → K} {y : V → J → K}
  {p : I → J} {C : J → I → K} {d : V → ℕ} {P H : Finset V}
  {u : Option (V × I)} {v : Option (V × J)} {h : V} {f : V → K}

/-!
# Combining two search results

The key is the largest physical coordinate and, for that coordinate,
the earliest rank. The two lists may use different clocks.
-/

def ahead (d : V → ℕ) (r : I → ℕ) (q : J → ℕ) (a : V × I) (b : V × J) :=
  d b.1 ≤ d a.1 ∧ (b.1 = a.1 → r a.2 ≤ q b.2)

instance (d : V → ℕ) (r : I → ℕ) (q : J → ℕ) (a : V × I) (b : V × J) :
    Decidable (ahead d r q a b) := by unfold ahead; infer_instance

def Best (d : V → ℕ) (r : I → ℕ) (s : V × I → Prop) : Option (V × I) → Prop
  | none => ∀ i, ¬ s i
  | some a => s a ∧ ∀ i, s i → ahead d r r a i

def inZone (r : I → ℕ) (n : ℕ) (x : V → I → K) (P : Finset V) (a : V × I) :=
  a.1 ∈ P ∧ Touch r n (x a.1) a.2

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem gold_iff : Gold r n x P d u ↔ Best d r (inZone r n x P) u := by
  constructor
  · intro g
    cases g with
    | miss h => exact fun i v => h i.1 v.1 i.2 v.2
    | hit m e k =>
      refine ⟨⟨m,e.contact⟩,fun i v => ⟨k _ v.1 _ v.2,?_⟩⟩
      intro z; dsimp only at z; exact e.early i.2 (by rw [← z]; exact v.2)
  cases u with
  | none => exact fun h => .miss fun i m j e => h (i,j) ⟨m,e⟩
  | some v =>
    intro h
    exact .hit h.1.1 ⟨h.1.2,fun j e => (h.2 (v.1,j) ⟨h.1.1,e⟩).2 rfl⟩
      fun i m j e => (h.2 (i,j) ⟨m,e⟩).1

variable {A : Type} {r' : A → ℕ} {e : V × I} {j : V × J} {z : V × A}

omit [Fintype V] [Fintype I] [Fintype J] [DecidableEq V] in
theorem ahead.then (t : ahead d r q e j) (w : ahead d q r' j z)
    (i : Function.Injective d) : ahead d r r' e z := by
  refine ⟨w.1.trans t.1,?_⟩
  intro k
  have b := i (le_antisymm t.1 (k ▸ w.1))
  exact (t.2 b).trans (w.2 (k.trans b.symm))

omit [Fintype V] [Fintype I] [Fintype J] [DecidableEq V] in
theorem ahead.swap (t : ¬ ahead d r q e j) : ahead d q r j e := by
  by_cases g : j.1 = e.1
  · exact ⟨by rw [g],fun _ => (lt_of_not_ge fun v => t ⟨by rw [g],fun _ => v⟩).le⟩
  exact ⟨(lt_of_not_ge (fun y => t ⟨y,fun x => (g x).elim⟩)).le,fun x => (g x.symm).elim⟩

end
end FastLDMI.Gliding
