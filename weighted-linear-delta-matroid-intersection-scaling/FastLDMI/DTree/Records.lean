import FastLDMI.DTree.Registry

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

/-! # Assembling the partition directory and its exact activity mask -/

omit [DecidableEq V] in
theorem groups_small (a : Heads g) (h : V) : Fintype.card I ≤ small g + 1 := by
  letI : Nonempty I := ⟨g h⟩
  obtain ⟨i,_,w⟩ := Finset.exists_max_image univ (fun i => Fintype.card (Part g i)) univ_nonempty
  have k : Largest g i := fun j => w j (mem_univ j)
  rw [← k.side_eq]
  exact groups_le a _

namespace Registry
variable {G : W → V} {φ : V → ℕ}

def build (v : Index W) (G : W → V) (ρ : W → V) (φ : V → ℕ) (t : ℕ) :
    Result (Registry (name G)) :=
  let u := v.labels G
  let call := part v G ρ φ t
  let d := u.value.typed (fun i => (call i).value) call
  ⟨⟨u.value,d.value⟩,u.cost+d.cost+steps [.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.jump,.write,.write]⟩

omit [Fintype V] [DecidableEq W] in
theorem build_at (v : Index W) (G : W → V) (ρ : W → V) (φ : V → ℕ) (t : ℕ)
    (i : Names G) :
    (build v G ρ φ t).value.items i = (part v G ρ φ t i).value :=
  congrFun ((v.labels G).value.typed_ok _ (part v G ρ φ t) _ (fun _ => rfl)).1 i

omit [Fintype V] [DecidableEq W] in
theorem head_at (v : Index W) (ρ : W → V) (φ : V → ℕ) (t : ℕ)
    (good : ∀ i : Names G, ∃ j : Part (name G) i, ρ j.val = i.val) (i : Names G) :
    ρ ((build v G ρ φ t).value.head i).val = i.val := by
  rw [head,build_at]
  exact center_eq _ (good i)

omit [Fintype V] [DecidableEq W] [Field K] in
theorem build_work (v : Index W) (G : W → V) (ρ : W → V) (h : W)
    (q : Flags J φ) (d : t ≤ k) :
    (build v G ρ φ t).cost ≤ 200*(small (name G)+1)*(Fintype.card W+1) := by
  let u := v.labels G
  let call := part v G ρ φ t
  let init := fun i => (call i).value
  have a := v.labels_work G
  have b := (u.value.typed_ok init call init (fun _ => rfl)).2
  have e : ∑ i, (call i).cost ≤ (39+55*Fintype.card W)*Fintype.card (Names G) :=
    (Finset.sum_le_sum (s:=univ) (fun i _ => part_work v G ρ i q d)).trans (by
      rw [sum_const,card_univ,smul_eq_mul,mul_comm])
  have g := groups_small (build v G ρ φ t).value.head h
  rw [u.value.length] at b
  rw [v.length] at a
  change u.cost ≤ _ at a
  change u.cost+(u.value.typed init call).cost+16 ≤ _
  nlinarith [Nat.mul_le_mul_left (Fintype.card W) g,Nat.zero_le (small (name G)*Fintype.card W)]

def Active (J : Jobs V K k) (t : ℕ) (ρ : W → V) {G : W → I} (r : Registry G) :=
  ∀ i, i ∈ r.busy ↔ portion volume J t (below ρ G i) ≠ 0

omit [Field K] [Fintype V] [DecidableEq W] in
theorem active (v : Index W) (G : W → V) (ρ : W → V)
    (q : Flags J φ) (d : t ≤ k) : Active J t ρ (build v G ρ φ t).value := by
  intro i
  rw [mem_busy,build_at]
  exact (testMark_spec _ _ q d).1

variable {G₀ : W → I} {u : Registry G₀}

omit [Field K] [Fintype V] [DecidableEq W] in
theorem Active.size (a : Active J t ρ u) :
    u.busy.card ≤ portion volume J t ρ := by
  rw [portion_split _ _ _ _ G₀]
  refine (show u.busy.card = ∑ _i ∈ u.busy, 1 by simp).le.trans ?_
  refine (sum_le_sum (fun i m => Nat.one_le_iff_ne_zero.mpr ((a i).mp m))).trans ?_
  exact sum_le_sum_of_subset (subset_univ _)

end Registry

end
end FastLDMI.DTree
