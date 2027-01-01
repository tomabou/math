import FastLDMI.Blocking.Pipe.Tier.ChordPath

/-! # Reservation tests use only the class of a representative -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}


def claim (w : Bins I) (u : Option I) (R : Finset I) : Result (Option (List I)) :=
  match u with
  | none => ⟨none,readNode 0 + formNode 0 + produce 1⟩
  | some i =>
    if i ∈ R then ⟨none,readNode 1 + fetch1 + test1 + formNode 0 + produce 1⟩
    else ⟨some (w.bucket (w.color i)),readNode 1 + fetch1 + test1 +
      fields 2 + 2*fetch1 + formNode 1 + produce 1⟩

theorem claim_cost (w : Bins I) (u : Option I) (R : Finset I) :
    (claim w u R).cost ≤ 24 := by
  cases u
  · simp only [claim];scalar_charges
  simp only [claim];split <;> scalar_charges

def Held (R U : Finset I) : Option (List I) → Prop
  | none => U ⊆ R
  | some xs => ¬U ⊆ R ∧ xs.Pairwise (· > ·) ∧ xs.toFinset = U

theorem grouped (x : SameClass χ U) : Grouped (fiber T χ) U :=
  fun _ a _ b => fiber_same (x _ a _ b)

theorem same_bucket (x : SameClass χ U) (e : V.image χ = U.image χ) (m : i ∈ V) :
    whole (fiber T χ) U = fiber T χ i := by
  obtain ⟨j,n,d⟩ := mem_image.mp (e ▸ mem_image_of_mem χ m : χ i ∈ U.image χ)
  exact ((grouped x).classOf n).trans (fiber_same d)

theorem claim_ok (z : Layout T w) (v : Found V u) (y : V ⊆ T)
    (e : V.image w.color = U.image w.color) (x : SameClass w.color U)
    (s : Sealed (fiber T w.color) R) :
    Held R (whole (fiber T w.color) U) (claim w u R).value := by
  cases u with
  | none =>
    change V = ∅ at v
    have q : U = ∅ := by
      ext j
      simp only [notMem_empty,iff_false]
      intro n
      have a : w.color j ∈ V.image w.color := e.symm ▸ mem_image_of_mem w.color n
      simp [v] at a
    simp [q,whole,Held,claim]
  | some i =>
    rw [same_bucket x e v,claim]
    by_cases h : i ∈ R
    · rw [if_pos h]
      exact s _ h
    rw [if_neg h]
    refine ⟨fun b => h (b (self_fiber (y v))),z.order _,?_⟩
    ext j
    rw [List.mem_toFinset,z.cells,in_fiber]

theorem held_none {u : Option (List I)} (h : Held R U u) (m : U ⊆ R) : u = none := by
  cases u
  · rfl
  exact (h.1 m).elim

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
