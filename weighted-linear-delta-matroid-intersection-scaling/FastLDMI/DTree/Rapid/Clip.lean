import FastLDMI.DTree.Single
import FastLDMI.Tier.Return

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

/-! # Principal restrictions containing a full pivot -/

variable {A Y : LDMI.Mat V K} {s t : Finset V}

def clip (s : Finset V) (A : LDMI.Mat V K) : LDMI.Mat s K :=
  fun i j => A i.val j.val

def part (s t : Finset V) : Finset s := univ.filter fun i => i.val ∈ t

def zeroOut (s : Finset V) (x : s → K) (i : V) : K :=
  if e : i ∈ s then x ⟨i,e⟩ else 0

omit [Fintype V] in
@[simp] theorem zero_at (x : s → K) (i : s) : zeroOut s x i.val = x i := by
  simp [zeroOut]

omit [Fintype V] in
@[simp] theorem part_mem (s t : Finset V) (i : s) : i ∈ part s t ↔ i.val ∈ t := by
  simp [part]

omit [Fintype V] [DecidableEq V] in
theorem alt_clip (s : Finset V) (a : Alt A) : Alt (clip s A) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

theorem clip_mv (s : Finset V) (x : s → K) (A : LDMI.Mat V K) (i : s) :
    mv A (zeroOut s x) i.val = mv (clip s A) x i := by
  unfold mv
  rw [← sum_subset (s₁:=s) (s₂:=univ) (subset_univ _) (by
    intro j _ n; simp [zeroOut,n])]
  rw [← sum_attach]
  simp [clip]

theorem clip_pivot (v : Pivot A t Y) (u : t ⊆ s) : Pivot (clip s A) (part s t) (clip s Y) := by
  intro x
  have sw : swapOn t (zeroOut s x) (mv A (zeroOut s x)) =
      zeroOut s (swapOn (part s t) x (mv (clip s A) x)) := by
    funext i
    by_cases e : i ∈ s
    · change swapOn _ _ _ (⟨i,e⟩ : s).val = zeroOut _ _ (⟨i,e⟩ : s).val
      rw [zero_at,swapOn,swapOn,clip_mv,zero_at]
      simp only [part_mem]
    have n : i ∉ t := fun p => e (u p)
    simp [swapOn,zeroOut,e,n]
  funext i
  have y := congrFun (v (zeroOut s x)) i.val
  rw [sw,clip_mv,swapOn,zero_at,clip_mv] at y
  simpa [swapOn] using y

theorem pivot_is (p : Pivot A t Y) (a : Alt A) (b : Alt Y) :
    Reg A t ∧ ∀ Z, Pivot A t Z → Z = Y := by
  have c := (p.reg a b ∅).mp (reg_empty _)
  rw [show t ∆ ∅ = t by ext; simp [mem_symmDiff]] at c
  refine ⟨c,fun Z q => ?_⟩
  exact (congrArg (fun X : Matrix V V K => (fun i j => X i j))
    (Tier.pivot_unique (B:=Matrix.of A) (X:=Matrix.of Y) (Z:=Matrix.of Z) p a b q)).symm

end Rapid

end
end FastLDMI.DTree
