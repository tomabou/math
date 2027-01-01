import FastLDMI.Blocking.Pipe.Scalar.Mosaic

/-! Restrict masks to one lane, maintain an exact prefix of accepted rows, and distinguish local hits from earlier-block hits. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

namespace Layout
variable (l : Layout n ℓ N)

def portion (j : Fin ℓ) (T : Finset (Fin N)) :=
  univ.filter (fun i => l.site j i ∈ T)

@[simp] theorem portion_mem : row ∈ l.portion lane T ↔ l.site lane row ∈ T := by
  simp [portion]

theorem ordinary : row ∈ l.portion lane P \ l.portion lane S ↔ l.site lane row ∈ P \ S := by
  simp

def Prefix (Z T : Finset (Fin N)) (j : Fin ℓ) :=
  ∀ i, i ∈ Z ↔ i ∈ T ∧ l.block i < j

def Accepted (Z T : Finset (Fin N)) (D : Finset (Fin ℓ)) :=
  ∀ i, i ∈ Z ↔ i ∈ T ∧ l.block i ∈ D

theorem before (a : l.Accepted Z T D) (e : ∀ i, i ∈ D ↔ i < lane) :
    l.Prefix Z T lane := by
  intro i
  rw [a i,e]

def collect (j : Fin ℓ) (Z : Finset (Fin N)) (F : Finset (Fin n)) :=
  Z ∪ F.image (l.site j)

theorem collect_mem {F : Finset (Fin n)} :
    i' ∈ l.collect lane Z F ↔ i' ∈ Z ∨ l.block i' = lane ∧ l.index i' ∈ F := by
  rw [collect,mem_union,mem_image]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,e,rfl⟩;simp [e]
  rintro ⟨rfl,e⟩
  exact ⟨_,e,l.site_pair _⟩

theorem accept (a : l.Accepted Z T D) (j : Fin ℓ) :
    l.Accepted (l.collect j Z (l.portion j T)) T (insert j D) := by
  intro i
  rw [collect_mem,a i,portion_mem,mem_insert]
  by_cases h : l.block i = j
  · subst j;simp;tauto
  simp [h]

end Layout

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
