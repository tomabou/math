import FastLDMI.DTree.Beacon
import FastLDMI.DTree.Machine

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

/-! # Subaxes, chosen centres and activity bits -/

structure Registry (g : W → I) where
  labels : Index I
  items : ∀ i, Index (Part g i) × Part g i × Bool

namespace Registry

variable {G : W → V} {j : Names G} {φ : V → ℕ}

def head (a : Registry g) : Heads g := fun i => (a.items i).2.1

def rows (a : Registry g) : Rows g := fun i => (a.items i).1

def busy (a : Registry g) : Finset I := Blocking.Emit.bits (fun i => (a.items i).2.2)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem mem_busy (a : Registry g) (i : I) : i ∈ a.busy ↔ (a.items i).2.2 := by
  simp [busy,Blocking.Emit.bits]

def seed (d : Index (Part (name G) j)) : Part (name G) j :=
  d.list.head (by
    obtain ⟨i,_,e⟩ := mem_image.mp j.property
    have h := d.contains ⟨i,Subtype.ext e⟩
    intro w; rw [w] at h; contradiction)

def center (ρ : W → V) (d : Index (Part (name G) j)) :=
  d.find (seed d) fun i => ⟨decide (ρ i.val = j.val),
    steps [.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype V] [DecidableEq W] in
theorem center_work (ρ : W → V) (d : Index (Part (name G) j)) :
    (center ρ d).cost ≤ 9+20*d.len := d.find_cost (n:=6) _ (fun _ => le_rfl)

omit [Fintype V] [DecidableEq W] in
theorem center_eq (d : Index (Part (name G) j)) (m : ∃ i : Part (name G) j, ρ i.val = j.val) :
    ρ (center ρ d).value.val = j.val :=
  d.find_hit (p:=fun i => ρ i.val = j.val) _ (fun _ => decide_eq_true_iff) m

def part (v : Index W) (G : W → V) (ρ : W → V) (φ : V → ℕ) (t : ℕ) (j : Names G) :
    Result (Index (Part (name G) j) × Part (name G) j × Bool) :=
  let d := sectionList v (name G) j
  let a := center ρ d.value
  let b := testMark φ (below ρ (name G) j) t d.value
  ⟨(d.value,a.value,b.value),d.cost+a.cost+b.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,
      .read,.read,.jump,.read,.read,.read,.write,.write]⟩

omit [Field K] [Fintype V] [DecidableEq W] in
theorem part_work (v : Index W) (G : W → V) (ρ : W → V) (j : Names G)
    (q : Flags J φ) (d : t ≤ k) :
    (part v G ρ φ t j).cost ≤ 39+55*Fintype.card W := by
  let r := sectionList v (name G) j
  have a := center_work ρ r.value
  have b := (testMark_spec r.value (below ρ (name G) j) q d).2
  have c : r.value.len ≤ Fintype.card W := r.value.length.le.trans (Fintype.card_subtype_le _)
  have e : r.cost ≤ 7+15*Fintype.card W := by rw [← v.length]; exact section_cost ..
  change r.cost+(center ρ r.value).cost+(testMark φ (below ρ (name G) j) t r.value).cost+20 ≤ _
  omega

end Registry

end
end FastLDMI.DTree
