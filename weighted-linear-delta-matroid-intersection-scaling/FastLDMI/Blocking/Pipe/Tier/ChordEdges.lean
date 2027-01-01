import FastLDMI.Blocking.Pipe.Tier.ChordForward

/-! # Equality constraints between two tips -/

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


def EqualAt (χ : I → I) (u v : Option I) : Prop :=
  ∀ i, u = some i → ∀ j, v = some j → χ i = χ j

theorem constant_single (χ : I → I) (i : I) : SameClass χ {i} := by
  intro a s b r
  rw [mem_singleton.mp s,mem_singleton.mp r]

theorem constant_nil (χ : I → I) : SameClass χ ∅ := by simp [SameClass]

theorem same_join (x : Found U u) (y : Found V v) :
    SameClass χ (U ∪ V) ↔ SameClass χ U ∧ SameClass χ V ∧ EqualAt χ u v := by
  constructor
  · intro h
    refine ⟨fun _ a _ b => h _ (mem_union_left _ a) _ (mem_union_left _ b),
      fun _ a _ b => h _ (mem_union_right _ a) _ (mem_union_right _ b),?_⟩
    rintro i rfl j rfl
    exact h _ (mem_union_left _ x) _ (mem_union_right _ y)
  rintro ⟨h,r,e⟩
  cases u with
  | none =>
    change U = ∅ at x
    simpa [x] using r
  | some i =>
    cases v with
    | none =>
      change V = ∅ at y
      simpa [y] using h
    | some j =>
      have d : ∀ a ∈ U ∪ V, χ a = χ i := by
        intro a l
        rcases mem_union.mp l with q|q
        · exact h _ q _ x
        exact (r _ q _ y).trans (e i rfl j rfl).symm
      exact fun _ a _ b => (d _ a).trans (d _ b).symm

def addEdge (u v : Option I) (c : List (I × I)) : Result (List (I × I)) :=
  match u,v with
  | some i, some j =>
    ⟨(i,j)::c,2*readNode 1 + 2*formNode 2 + produce 1⟩
  | _,_ => ⟨c,2*readNode 1 + produce 1⟩

def Inside (T : Finset I) (c : List (I × I)) :=
  ∀ z ∈ c, z.1 ∈ T ∧ z.2 ∈ T

def Joined (χ : I → I) (c : List (I × I)) :=
  ∀ z ∈ c, χ z.1 = χ z.2

theorem addEdge_ok (x : Found U u) (y : Found V v)
    (a : U ⊆ T) (b : V ⊆ T) (h : Inside T c) :
    Inside T (addEdge u v c).value := by
  cases u <;> cases v <;> try exact h
  intro z p
  rcases List.mem_cons.mp p with rfl|q
  · exact ⟨a x,b y⟩
  exact h _ q

theorem addEdge_iff (χ : I → I) (u v : Option I) (c : List (I × I)) :
    Joined χ (addEdge u v c).value ↔ EqualAt χ u v ∧ Joined χ c := by
  cases u <;> cases v <;> simp [Joined,EqualAt,addEdge]

theorem addEdge_cost (u v : Option I) (c : List (I × I)) :
    (addEdge u v c).value.length ≤ c.length+1 ∧
      (addEdge u v c).cost ≤ 30 := by
  cases u <;> cases v <;> simp only [addEdge,List.length_cons] <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
