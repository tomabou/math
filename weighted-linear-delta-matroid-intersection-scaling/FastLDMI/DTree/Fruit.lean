import FastLDMI.DTree.Locate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # Costed support and line of an exposed child -/

variable {r : W → K}

def emitPattern (v : Index W) (h i : W) :=
  v.fill false (fun j => ⟨decide (i ≠ h ∧ (j = i ∨ j = h)),
    steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.jump,.jump,.write]⟩)

omit [Fintype W] in
theorem emitPattern_spec (v : Index W) (h i : W) :
    (emitPattern v h i).value = (fun j => decide (i ≠ h ∧ (j = i ∨ j = h))) ∧
    (emitPattern v h i).cost ≤ 8+19*v.len :=
  v.fill_spec (n:=12) _ _ _ (fun _ => rfl) (fun _ => le_rfl)

def emitRay (v : Index W) (ρ : W → V) (x : Traverse.State V K)
    (B : Matrix V V K) (h i : W) :=
  v.fill 0 (fun j =>
    let c := Tag.gated ρ x.q B (some j) (some i)
    ⟨(if i = j then 1 else 0) + (if i = h then 0 else c.value),
      c.cost + steps [.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
        .read,.jump,.read,.read,.jump,.read,.read,.add,.write]⟩)

omit [Fintype V] [DecidableEq V] in
theorem emitRay_spec (v : Index W) (ρ : W → V) (x : Traverse.State V K)
    (B : Matrix V V K) (h i : W) :
    (emitRay v ρ x B h i).value = (atLeaf x B ρ h i).ray ∧
    (emitRay v ρ x B h i).cost ≤ 8+58*v.len := by
  apply v.fill_spec (n:=51)
  · intro j
    by_cases a : i = h
    · subst i; simp [atLeaf,short,Star.delta]
    simp only [atLeaf,if_neg a,stem_cell,tight_apply,Tag.gated,Function.comp_apply,submatrix_apply]
  exact fun _ => le_rfl

def generate (v : Index W) (ρ : W → V) (x : Traverse.State V K)
    (B : Matrix V V K) (h i : W) : Result (Answer W K) :=
  let j := emitPattern v h i
  let b := emitRay v ρ x B h i
  ⟨⟨Blocking.Emit.bits j.value,b.value⟩,j.cost+b.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem generate_spec (v : Index W) (ρ : W → V) (x : Traverse.State V K)
    (B : Matrix V V K) (h i : W) :
    (generate v ρ x B h i).value = atLeaf x B ρ h i ∧
    (generate v ρ x B h i).cost ≤ 29+77*v.len := by
  obtain ⟨q,j⟩ := emitPattern_spec v h i
  obtain ⟨a,b⟩ := emitRay_spec v ρ x B h i
  have e : Blocking.Emit.bits (emitPattern v h i).value = (atLeaf x B ρ h i).chosen := by
    rw [q]
    ext k
    by_cases u : i = h
    · simp [u,atLeaf,short]
    simp only [atLeaf,if_neg u,Blocking.Emit.bits,mem_filter,mem_univ,true_and,
      decide_eq_true_eq,pattern,mem_symmDiff,mem_singleton]; grind
  simp only [generate,a,e,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

variable [DecidableEq K]

def sprout (v : Index W) (ρ : W → V) (x : Traverse.State V K)
    (B : Matrix V V K) (h : W) (r : W → K) : Result (Answer W K) :=
  let s := chooseLeaf v h r
  let y := generate v ρ x B h s.value
  ⟨y.value,s.cost+y.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.jump,.write]⟩

theorem sprout_spec (p : Slice (z.stage 0) ρ h)
    (c : z.contact = Route.roots (z.stage 0)) (σ : V ≃ Fin m) (v : Index W) (n : r ≠ 0) :
    let b := sprout v ρ (z.stage 0) z.contact h r
    Claim z σ (Nat.zero_le k) ρ h (r h ≠ 0) b.value ∧
      r ⬝ᵥ b.value.ray ≠ 0 ∧ b.cost ≤ 100*(Fintype.card W + 1) := by
  obtain ⟨s,e,t⟩ := chooseLeaf_hit v h n
  obtain ⟨a,q⟩ := generate_spec v ρ (z.stage 0) z.contact h (chooseLeaf v h r).value
  obtain ⟨j,m⟩ := bottom p c σ s e
  dsimp only [sprout]
  rw [a,steps]
  rw [v.length] at t q
  exact ⟨j,m,by simp only [List.length_cons,List.length_nil]; omega⟩

end
end FastLDMI.DTree
