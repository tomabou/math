import FastLDMI.DTree.Rapid.Spray

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # Invariant of a contiguous segment of the light-child pass -/

variable {c₁ c₂ : Slots.Chart g T K R}

def Needs (p : Online.Layout g T R) (d w : Finset I) (c : Slots.Chart g T K R)
    (post : Post g K) (fee : Fee g K) (ask : Children g K) (r : Replies g K) (l : List I) :=
  ∀ j ∈ l, Offered c j (p.lookup j) ∧ j ∈ d ∧ j ∉ w ∧ Pays post fee ask j (r j)

structure Pass (p : Online.Layout g T R) (a : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (d w : Finset I) (post : Post g K)
    (l : List I) (r : Replies g K) (c : Slots.Chart g T K R)
    (Z : LDMI.Mat (Slots T I R) K) (r₁ : Replies g K) (c₁ : Slots.Chart g T K R)
    (Z₁ : LDMI.Mat (Slots T I R) K) : Prop where
  served : ∀ j ∈ l, post j (r₁ j)
  outside : ∀ j ∉ l, r₁ j = r j
  seats : ∀ j, Offered c j (p.lookup j) → Offered c₁ j (p.lookup j)
  valid : Slots.Valid a E F B d (l.toFinset ∪ w) c₁ (signals r₁) Z₁
  pivot : Pivot (spray p r₁ l Z) (swaps T R l) Z₁

namespace Pass
variable (x : Pass p a E F B d w post l₁ r c Z r₁ c₁ Z₁)
    (u : l₁.Disjoint l₂)

theorem nil (p : Online.Layout g T R) (r : Replies g K) (post : Post g K)
    (v : Slots.Valid a E F B d w c (signals r) Z) :
    Pass p a E F B d w post [] r c Z r c Z :=
  ⟨by simp,fun _ _ => rfl,fun _ h => h,by simpa using v,
    by simpa [swaps,spray] using Pivot.nil Z⟩

include x u in
theorem next (y : Needs p d w c post fee ask r (l₁++l₂)) :
    Needs p d (l₁.toFinset ∪ w) c₁ post fee ask r₁ l₂ := by
  intro j m
  obtain ⟨o,k,n,z⟩ := y j (List.mem_append_right _ m)
  have t : j ∉ l₁ := fun h => u h m
  rw [x.outside j t]
  exact ⟨x.seats _ o,k,by simp [t,n],z⟩

include x u in
theorem append (y : Pass p a E F B d (l₁.toFinset ∪ w) post l₂ r₁ c₁ Z₁ r₂ c₂ Z₂) :
    Pass p a E F B d w post (l₁++l₂) r c Z r₂ c₂ Z₂ := by
  refine ⟨?_,?_,fun j v => y.seats j (x.seats j v),?_,spray_pivot u y.outside x.pivot y.pivot⟩
  · intro j h
    rcases List.mem_append.mp h with m|m
    · rw [y.outside j (u m)]
      exact x.served j m
    exact y.served j m
  · intro j h
    rw [y.outside j (fun v => h (List.mem_append_right _ v)),
      x.outside j (fun v => h (List.mem_append_left _ v))]
  rw [List.toFinset_append,union_comm l₁.toFinset,union_assoc]
  exact y.valid

include u in
theorem fees (fee : Fee g K)
    (y : Pass p a E F B d (l₁.toFinset ∪ w) post l₂ r₁ c₁ Z₁ r₂ c₂ Z₂) :
    (∑ j ∈ l₁.toFinset, fee j (r₁ j)) + (∑ j ∈ l₂.toFinset, fee j (r₂ j)) =
      ∑ j ∈ (l₁++l₂).toFinset, fee j (r₂ j) := by
  have m : Disjoint l₁.toFinset l₂.toFinset := disjoint_left.mpr
    (fun _ t b => u (List.mem_toFinset.mp t) (List.mem_toFinset.mp b))
  rw [List.toFinset_append,sum_union m]
  exact congrArg (· + _) (sum_congr rfl (fun j n => by
    rw [y.outside j (u (List.mem_toFinset.mp n))]))

end Pass

end Rapid

end
end FastLDMI.DTree
