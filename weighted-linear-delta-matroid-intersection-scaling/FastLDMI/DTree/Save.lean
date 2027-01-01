import FastLDMI.DTree.Account

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Returning the support and primitive line -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g Bool K R}

variable {p : Layout g Bool R} {x y : State g Bool K R}

variable {z : Heads g} {ψ : R → V} {k : I}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]
    {M : ℕ} {U : ℝ} {A : LDMI.Mat (Slots Bool I R) K}
    {u : Index I} {v : Index V} {o : Index (Axes Bool I)}

variable {E : Matrix Bool Bool K} {F : Matrix Bool V K}


def save (v : Index V) (o : Index (Axes Bool I)) (a : Heads g) (h : V)
    (x : State g Bool K R) (z : Plan I) :=
  let q := assemble v x.replies
  let y := extract o x z.action z.lights (inl true)
  let u := delivery v a (signals x.replies) h y.value
  (⟨⟨q.value,u.value⟩,q.cost+y.cost+u.cost+steps [.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.write,.write]⟩ : Result (Answer V K))

def predicted (a : Heads g) (h : V) (E : Matrix Bool Bool K) (F : Matrix Bool V K)
    (B : Matrix V V K) (x : Replies g K) :=
  let v := signals x
  output a v h (((table a v E F B)⁻¹).col (inl true))

omit [DecidableEq K] in
theorem save_ok (v : Index V) (o : Index (Axes Bool I)) (h : V) (z : Plan I)
    (t : Alt E) (q : Alt B) (s : Stage a E F B b z.action z.lights c x) :
    (save v o a h x z).value.chosen = choices x.replies ∧
    (save v o a h x z).value.ray = predicted a h E F B x.replies ∧
    (save v o a h x z).cost ≤ 51+44*Fintype.card V+(42+26*x.table.patches.length)*o.len := by
  let y := extract o x z.action z.lights (inl true)
  have n : inl true ∈ window Bool z.action := by simp [window]
  obtain ⟨e₀,t₀⟩ := assemble_ok v x.replies
  obtain ⟨e₁,t₁⟩ := extract_ok o t q s n
  obtain ⟨e₂,t₂⟩ := delivery_ok v a (signals x.replies) h y.value
  refine ⟨e₀,e₂.trans ?_,?_⟩
  · rw [show y.value = _ from e₁,response_clip s.active.quiet
      (clip_solution s.active.quiet t q s.active.ready n).1]
    rfl
  change (assemble v x.replies).cost+y.cost+(delivery v a (signals x.replies) h y.value).cost+
    23 ≤ _
  rw [v.length] at t₀ t₂
  change y.cost ≤ _ at t₁
  omega

end Online

end
end FastLDMI.DTree
