import FastLDMI.Global.Delivery.Rows

/-! # Specifications of the divide and conquer transfers -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

def Agrees (C : Finset V) (X A : Matrix V W K) :=
  ∀ i ∈ C, ∀ j, X i j = A i j

def Partial (l : Pack V K) (Y : Finset V) (X A : Matrix V W K)
    (z : Matrix V W K × List (Shot V W K)) :=
  Agrees (zone l Y) z.1 (result l A) ∧
  (∀ i ∉ zone l Y, ∀ j, z.1 i j = X i j) ∧
  z.2 = generated l A

def Middle (l : Pack V K) (X A : Matrix V W K)
    (z : Matrix V W K × List (Shot V W K)) :=
  Agrees (scope l) z.1 (result l A) ∧
  (∀ i ∉ scope l, ∀ j, z.1 i j = X i j) ∧
  z.2 = generated l A

theorem subset_middle (Y : Finset V) (l : Pack V K) : scope l ⊆ zone l Y :=
  subset_union_right

theorem child_zone (a : scope r₀ ⊆ scope l) : zone r₀ (scope l) = scope l :=
  Finset.union_eq_left.mpr a

theorem lift_left (x : Agrees (zone (l++r₀) Y) X A) :
    Agrees (zone l (scope (l++r₀))) X A := by
  have v : scope l ⊆ scope (l++r₀) := by rw [scope_add]; exact subset_union_left
  rw [child_zone v]
  exact fun i h => x i (subset_middle Y _ h)

theorem lift_right (a : Partial l (scope (l++r₀)) X A (B,P)) :
    Agrees (zone r₀ (scope (l++r₀))) B (result l A) := by
  have v : scope r₀ ⊆ scope (l++r₀) := by rw [scope_add]; exact subset_union_right
  rw [child_zone v]
  exact fun i h => a.1 i (mem_union_left _ h)

theorem assemble (a : Partial l (scope (l++r₀)) X A (B,P))
    (b : Partial r₀ (scope (l++r₀)) B (result l A) (E,Q)) :
    Middle (l++r₀) X A (E,P++Q) := by
  have c : scope l ⊆ scope (l++r₀) := by rw [scope_add]; exact subset_union_left
  have d : scope r₀ ⊆ scope (l++r₀) := by rw [scope_add]; exact subset_union_right
  simp only [Partial,child_zone c,child_zone d] at a b
  rw [Middle,result_add,generated_add]
  exact ⟨b.1,fun i h j => (b.2.1 i h j).trans (a.2.1 i h j),congrArg₂ _ a.2.2 b.2.2⟩

variable (input : Agrees (zone l Y) X A)

include ok pivot input in
theorem finished (z : Middle l X A (B,P))
    (u : Parcel.Total (rest l Y t) (P.map (term (rest l Y t))) B E) :
    Partial l Y X A (E,P) := by
  refine ⟨?_,?_,z.2.2⟩
  · intro i p j
    change E i j = _
    rw [u]
    by_cases h : i ∈ scope l
    · have r : i ∉ rest l Y t := fun w => (mem_sdiff.mp (mem_inter.mp w).1).2 h
      rw [if_neg r,add_zero]
      exact z.1 _ h j
    have p' : P = generated l A := z.2.2
    have e : B i j = A i j := (z.2.1 i h j).trans (input i p j)
    have av : avoids l i := fun r => h (mem_scope.mpr r)
    rw [e]
    split
    · rename_i k
      rw [ordinary (together ok.ordered pivot _ k) k A,p']
    rename_i k
    have c : ∀ s ∈ l, i ∉ s.active := by
      intro s r v
      exact k (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp p).resolve_right h,h⟩,
        (aligned ok.ordered av r v t pivot).1⟩)
    rw [add_zero,absent av c]
  intro i p j
  have h : i ∉ rest l Y t :=
    fun c => p (mem_union_left _ (mem_sdiff.mp (mem_inter.mp c).1).1)
  change E i j = _
  rw [u,if_neg h,add_zero]
  exact z.2.1 i (fun c => p (mem_union_right _ c)) j

end
end FastLDMI.Global.Delivery
