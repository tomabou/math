import FastLDMI.DTree.Light

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Materializing one column, output mask, and response -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}


def selected (d : Finset I) : Axes T I → Bool
  | inl _ => true
  | inr (inl j) | inr (inr j) => decide (j ∈ d)

def extract (u : Index (Axes T I)) (x : State g T K R) (d w : Finset I)
    (k : Axes T I) :=
  u.fill 0 fun i =>
    let z := entry x.table.base (index R w i) (index R w k) x.table.patches
    ⟨if selected d i then z.value else 0,z.cost+steps [.read,.jump,.read,
      .jump,.read,.read,.write,.read,.jump,.read,.jump,.read,.read,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,
      .read,.jump,.write]⟩

theorem extract_ok (u : Index (Axes T I)) (t : Alt E) (q : Alt B)
    (e : Stage a E F B b d w c x) {k : Axes T I} (n : k ∈ window T d) :
    let z := extract u x d w k
    z.value = clip d (((table a (signals x.replies) E F B)⁻¹).col k) ∧
    z.cost ≤ 8+(42+26*x.table.patches.length)*u.len := by
  have h := e.active
  dsimp only
  rw [← h.models.col h.quiet t q h.ready h.pivot h.alt n]
  rw [show 42+26*x.table.patches.length = 7+(35+26*x.table.patches.length) by omega]
  unfold extract
  apply Index.fill_spec (n:=35+26*x.table.patches.length)
  · intro i
    have o : selected d i = true ↔ i ∈ window T d := by
      rcases i with i|(i|i) <;> simp [selected,window]
    dsimp only
    simp only [clip,o]
    rfl
  intro i
  simp only [entry_cost,steps,List.length_cons,List.length_nil]
  omega

def assemble (u : Index V) (x : Replies g K) : Result (Finset V) :=
  let s := u.fill false fun i => ⟨decide (⟨i,rfl⟩ ∈ (x (g i)).chosen),
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩
  ⟨Blocking.Emit.bits s.value,s.cost+steps [.read,.read,.jump,.write]⟩

omit [Field K] [Fintype I] [DecidableEq I] in
theorem assemble_ok (u : Index V) (x : Replies g K) :
    (assemble u x).value = choices x ∧ (assemble u x).cost ≤ 12+16*u.len := by
  let f := fun i => (⟨decide (⟨i,rfl⟩ ∈ (x (g i)).chosen),9⟩ : Result Bool)
  have e := u.fill_spec (n:=9) false f _ (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨?_,show (u.fill false f).cost + 4 ≤ _ from by omega⟩
  ext i
  change i ∈ Blocking.Emit.bits (u.fill false f).value ↔ _
  simp [e.1,f,choices,paste]

def delivery (u : Index V) (a : Heads g) (v : Signals g K) (h : V)
    (y : Axes Bool I → K) :=
  u.fill 0 fun i =>
    let j := g i
    let e : Part g j := ⟨i,rfl⟩
    ⟨if i = h then -(y (inl false)) else
      if e = a j then y (hub Bool j) else y (arm Bool j) * v j e,
      steps [.read,.read,.read,.write,.read,.read,.jump,.read,.read,
       .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.mul,.write]⟩

omit [Fintype V] in
theorem delivery_ok (u : Index V) (a : Heads g) (v : Signals g K)
    (h : V) (y : Axes Bool I → K) :
    (delivery u a v h y).value = output a v h y ∧
    (delivery u a v h y).cost ≤ 8+28*u.len := by
  unfold delivery
  apply Index.fill_spec (n:=21)
  · intro i
    dsimp only [output,reply]
    rw [pin_cell]
    by_cases m : (⟨i,rfl⟩ : Part g (g i)) = a (g i)
    · rw [if_pos m,m,expand_here]; rfl
    rw [if_neg m,expand_away _ _ _ m]; rfl
  exact fun _ => le_rfl

end Online

end
end FastLDMI.DTree
