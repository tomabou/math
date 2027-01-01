import FastLDMI.Blocking.Pipe.Tier.ChordComponents

/-! # Materialize the labels and descending class lists in one reset -/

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

open Directory
variable [Fintype I] {z : Directory I}


structure Bins (I : Type) where
  color : I → I
  bucket : I → List I

structure Layout (T : Finset I) (b : Bins I) : Prop where
  order : ∀ i, (b.bucket i).Pairwise (· > ·)
  cells : ∀ i j, j ∈ b.bucket i ↔ j ∈ T ∧ b.color j = i

def classes (r : Room o) (T : Finset I) (φ : I → I) (c : List (I × I)) :
    Result (Bins I) :=
  let z := Directory.start o φ T
  let p := weave r z.value c
  let m := Directory.reset o p.value
  ⟨⟨m.value.base,m.value.index⟩,
    callWith 3 + z.cost + callWith 3 + p.cost + callWith 2 + m.cost +
    fields 2 + produce 2⟩

theorem posted (f : z.Funded r) (c : List (I × I)) :
    (weave r z c).value.listed = z.listed := by
  induction c generalizing z with
  | nil => rfl
  | cons e c ih =>
    obtain ⟨i,j⟩ := e
    simp only [weave,link]
    split
    · exact (ih (f.combine i j).funded).trans (f.combine i j).marks
    exact (ih (f.combine j i).funded).trans (f.combine j i).marks

theorem classes_ok (h : Canonical T φ) (s : Inside T c) (r : Room o) :
    let b := (classes r T φ c).value
    Layout T b ∧ Canonical T b.color ∧
      ∀ χ, Coarse T b.color χ ↔ Coarse T φ χ ∧ Joined χ c := by
  have k := Directory.fresh r φ T
  have v := posted k c
  have e := weave_ok k (by simpa only [Directory.key_start] using h) s
  simp only [Directory.key_start] at e
  refine ⟨⟨build_order r.sorted _ _,?_⟩,e⟩
  intro i j
  exact mem_build.trans (and_congr_left fun _ => by rw [v];rfl)

theorem classes_cost (r : Room o) (T : Finset I) (φ : I → I) (c : List (I × I)) :
    (classes r T φ c).cost ≤ 720*r.term*c.length + 384*(o.axis.len+1) := by
  have z := Directory.start_cost o φ T
  have t := weave_cost (Directory.fresh r φ T) c
  have v : reserve r (Directory.start o φ T).value = 0 := Nat.mul_zero _
  rw [v] at t
  have m := Directory.reset_cost o (weave r (Directory.start o φ T).value c).value
  simp only [classes]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
