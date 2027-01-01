import FastLDMI.DTree.Tag

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Initial slots with one provisional atom per arm -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}


def mark (z : Heads g) (ψ : R → V) : Slots T I R → Tag g T
  | inl i => Tag.point z i
  | inr (inl j) => .hub j
  | inr (inr r) => .atom (g (ψ r)) ⟨ψ r,rfl⟩

def deck (T K : Type) [Field K] (z : Heads g) (ψ : R → V) : Slots.Chart g T K R :=
  fun i => (mark z ψ i).view K

def swap (c : Slots.Chart g T K R) (j : I) (v : Part g j → K) :=
  Function.update c (old T R j) (.arm j v)

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] [DecidableEq R] [DecidableEq T] in
theorem models (z : Heads g) (ψ : R → V) : Models (deck T K z ψ) ∅ (atoms K z) := by
  rintro (i|(i|i)) <;> simp [deck,index,old,arm,mark,Tag.point_view]

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] [DecidableEq V] [Field K] in
theorem models_swap {v : Signals g K} (m : Models c ∅ v)
    (j : I) (u : Part g j → K) :
    Models (swap c j u) ∅ (Function.update v j u) := by
  rintro (i|(i|i))
  · simpa [swap,index,old,arm,Channel.liftSignal] using m (inl i)
  · simpa [swap,index,old,arm,Channel.liftSignal] using m (inr (inl i))
  by_cases e : i = j
  · subst i
    simp [swap,index,old,arm,Channel.liftSignal]
  simpa [swap,index,old,arm,e,Channel.liftSignal] using m (arm T i)

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] [DecidableEq T]
  [DecidableEq R] [DecidableEq I] in
theorem offered (z : Heads g) (t : ∀ i, ψ (p.lookup k i) = i.val) :
    Offered (deck T K z ψ) k (p.lookup k) := by
  rintro ⟨i,e⟩; subst k
  exact congrArg (fun v : V => Channel.arm (g:=g) (T:=T) (g v)
    (Star.unitVec K ⟨v,rfl⟩)) (t ⟨i,rfl⟩)

omit [Fintype T] [Fintype I] [Fintype V] [Fintype R] in
theorem offered_swap (m : Offered c k (p.lookup k)) (j : I) (u : Part g j → K) :
    Offered (swap c j u) k (p.lookup k) := by
  intro i
  rw [swap,Function.update_of_ne (by simp [raw,old])]
  exact m i

def packed (p : Layout g T R) (a z : Heads g) (ψ : R → V) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) :=
  p.slots.table fun i k =>
    let y := Tag.entry a E F B (mark z ψ i) (mark z ψ k)
    ⟨y.value,y.cost+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,
      .read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,.read,.read,.read,
      .read,.read,.read,.jump,.write]⟩

omit [Fintype T] [Fintype I] [Fintype R] in
theorem packed_ok (p : Layout g T R) (a z : Heads g) (ψ : R → V) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) :
    (packed p a z ψ E F B).value = Slots.read a E F B (deck T K z ψ) ∧
    (packed p a z ψ E F B).cost ≤ 140*(p.slots.len+1)^2 := by
  unfold packed
  apply Index.table_spec (k:=120)
  · intro i k
    exact Tag.entry_val a E F B _ _
  exact fun _ _ => le_rfl

end Online

end
end FastLDMI.DTree
