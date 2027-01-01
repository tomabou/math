import FastLDMI.DTree.Ready

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Installing the chosen vector and advancing the pivot -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable [DecidableEq K]

def cash (n b k : ℕ) : ℕ :=
  80*(1+n+b)*(1+k) + 300*(n+1)*b + 28


omit [Fintype V] [DecidableEq V] in
theorem finish_replies (p : Layout g T R) (x : State g T K R)
    (g₀ : Kernels) (b : ℕ) (j : I) (z : Answer (Part g j) K) :
    (finish p g₀ b x j z).value.replies = Function.update x.replies j z := rfl

theorem Stage.finish_ok (h : MM.Realizes g₀ ε S T' C D)
    (a₀ : Stage a E F B b d w c x) (o : Offered c j (p.lookup j))
    (t : Alt E) (q : Alt B) (k : j ∈ d) (n : j ∉ w)
    (z : Answer (Part g j) K) (hit : trial (p.lookup j) x.table.current ⬝ᵥ z.ray ≠ 0) :
    let u := finish p g₀ b x j z
    Stage a E F B b d (insert j w) (Slots.set c j z.ray) u.value ∧
    ∃ f : ℕ, f*b+u.value.table.patches.length = x.table.patches.length+1 ∧
      (u.cost : ℝ) ≤ cash p.slots.len b (p.rows j).len +
        f*refresh C D ε p.slots.len b := by
  let i := Slots.fresh T R j
  let r := coordinates T I (p.lookup j)
  let v := Batch.populate p.slots (p.rows j) i r z.ray x.table
  let x' := old T R j
  let N := (left T R w).erase x'
  obtain ⟨v₁,v₂⟩ := Batch.populate_spec a₀.ready.base p.slots (p.rows j) i r z.ray
  have a₁ : Arms.Finish.Ready v.value (insert x' N) b := by
    have m : x' ∈ left T R w := old_left T R n
    rw [show insert x' N = left T R w from insert_erase m]
    unfold v
    rw [v₁]
    exact Batch.scaled_ready a₀.ready (fresh_left T R n) (fun _ => raw_left T w _) _
  have hv : v.value.current = mixed i r z.ray x.table.current :=
    by unfold v; rw [v₁,Batch.current_scaled]
  have e : Edge v.value.current x' i :=
    by rw [hv]; exact (Slots.edge a₀.ready.now _ _).mpr hit
  have m : i ∈ N := mem_erase.mpr ⟨by nofun,fresh_left T R n⟩
  obtain ⟨s,e',f,j',h'⟩ := Buffer.advance_ok h p.slots a₁ m (notMem_erase _ _) e
  let l := Buffer.advance p.slots g₀ b v.value x' i
  have z' : v.value.patches.length = x.table.patches.length := by
    unfold v; rw [v₁]; simp [Batch.scaled]
  intro u
  refine ⟨⟨?_,?_⟩,f,j'.trans (congrArg Nat.succ z'),?_⟩
  · change Slots.Valid _ _ _ _ _ _ _ (signals (Function.update x.replies j z)) l.value.current
    unfold l
    rw [signals_set,e',hv]
    exact a₀.active.next o t q k n hit
  · rw [left_insert]
    exact s
  have cost : v.cost ≤ 80*(1+p.slots.len+b)*(1+(p.rows j).len) :=
    v₂.trans (by gcongr; exact a₀.ready.short.le)
  have y : (v.cost:ℝ) ≤ ((80*(1+p.slots.len+b)*(1+(p.rows j).len):ℕ):ℝ) := by
    exact_mod_cast cost
  change (((v.cost+l.cost+28:ℕ):ℝ) ≤ _)
  change (l.cost:ℝ) ≤ _ at h'
  rw [cash]
  push_cast at h' y ⊢
  linarith

end Online

end
end FastLDMI.DTree
