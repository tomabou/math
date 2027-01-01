import FastLDMI.DTree.Select

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Scalar access to the duplicated matrix -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}


def index (a : Heads g) : Axes T V → T ⊕ V
  | inl i => inl i
  | inr (inl j) => inr (a (g j)).val
  | inr (inr j) => inr j

def vertex : T ⊕ V → Option V
  | inl _ => none
  | inr j => some j

def read (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (i j : Axes T V) : Result K :=
  let x := index a i
  let y := index a j
  let c := Tag.contact B (vertex x) (vertex y)
  ⟨match x,y with
    | inl t,inl u => E t u
    | inl t,inr v => F t v
    | inr v,inl t => -(F t v)
    | inr _,inr _ => -c.value,
    c.cost+steps [
      .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.write,
      .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.write,
      .read,.jump,.read,.write,.read,.jump,.read,.write,.read,.read,.read,.jump,
      .read,.jump,.read,.jump,.read,.read,.read,.read,.add,.write]⟩

omit [DecidableEq T] [DecidableEq V] [DecidableEq I] [Fintype T] [Fintype V] [Fintype I] in
theorem read_ok (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) :
    Serves (read a E F B) (copies (Port.hub a) E F B) := by
  constructor
  · rintro (i|(i|i)) (j|(j|j)) <;> rfl
  exact fun _ _ => by change 74 ≤ 100;decide

end Match

end
end FastLDMI.DTree
