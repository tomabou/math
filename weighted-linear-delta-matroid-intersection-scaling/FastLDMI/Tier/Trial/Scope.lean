import FastLDMI.Tier.Stream.Expand

/-!
# Restricting a test to its own physical component

The comparison is entrywise on a principal block. The other rows need
not agree anywhere. An operation outside the block preserves the
comparison, while the same operation inside it can be applied to both
sides.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {I J K : Type} [DecidableEq I] [Fintype I] [Field K]
  {C D : I → Prop} {R S A M : Matrix I I K}


def EqualOn (C : I → Prop) (R S : Matrix I I K) :=
  ∀ i j, C i → C j → R i j = S i j

def Supported (C : I → Prop) (M : Matrix I I K) :=
  ∀ i j, M i j ≠ 0 → C i ∧ C j

def Confined (C : I → Prop) (M : Matrix I I K) :=
  ∀ i j, M i j ≠ (1 : Matrix I I K) i j → C i ∧ C j

def Separate (C D : I → Prop) := ∀ i, C i → ¬D i

def Hollow (C : I → Prop) (R : Matrix I I K) := ∀ i, ¬C i → ∀ j, R i j = 0

section
omit [Fintype I]

omit [DecidableEq I] [Field K] in
theorem EqualOn.weaken (a : EqualOn C R S) (b : ∀ i, D i → C i) : EqualOn D R S :=
  fun i j p q => a _ _ (b i p) (b j q)

omit [DecidableEq I] in
theorem Supported.widen (a : Supported C A) (b : ∀ i, C i → D i) : Supported D A :=
  fun i j p => ⟨b i (a i j p).1,b j (a i j p).2⟩

theorem Confined.widen (a : Confined C A) (b : ∀ i, C i → D i) : Confined D A :=
  fun i j p => ⟨b i (a i j p).1,b j (a i j p).2⟩

omit [DecidableEq I] in
theorem Supported.minus (a : Supported C A) : Supported C (-A) :=
  fun i j p => a i j (by simpa using p)

theorem Confined.column (a : Confined C M) {j : I} (p : ¬C j) (i : I) :
    M i j = (1 : Matrix I I K) i j := by
  by_contra e
  exact p (a i j e).2

theorem Confined.internal (a : Confined C M) {i j : I} (p : C j) (v : M i j ≠ 0) : C i := by
  by_cases h : i = j
  · exact h.symm ▸ p
  exact (a i j (by simpa [one_apply,h] using v)).1

omit [DecidableEq I] in
theorem EqualOn.add (a : EqualOn C R S) (M : Matrix I I K) : EqualOn C (R+M) (S+M) := by
  intro i j p q
  rw [add_apply,add_apply,a i j p q]

omit [DecidableEq I] in
theorem EqualOn.away (a : EqualOn C R S) (d : Separate C D) (v : Supported D M) :
    EqualOn C (R+M) S := by
  intro i j p q
  have h : M i j = 0 := by
    by_contra e; exact d i p (v i j e).1
  rw [add_apply,h,add_zero,a i j p q]

omit [DecidableEq I] in
theorem Hollow.add (g : Hollow C R) (v : Supported C M) : Hollow C (R+M) := by
  intro i p j
  have h : M i j = 0 := by
    by_contra e; exact p (v i j e).1
  rw [add_apply,h,add_zero,g i p]
end

theorem EqualOn.change (a : EqualOn C R S) (u : Confined C M) :
    EqualOn C (Mᵀ*R*M) (Mᵀ*S*M) := by
  intro i j p q
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases v : M k j = 0
  · simp [v]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [transpose_apply]
  by_cases d : M h i = 0
  · simp [d]
  rw [a h k (u.internal p d) (u.internal q v)]

theorem Confined.entry (v : Confined D M) {i : I} (h : ¬D i) (R : Matrix I I K) (j : I) :
    (Mᵀ * R) i j = R i j := by
  rw [Matrix.mul_apply]
  simp [v.column h,one_apply]

theorem EqualOn.skip (a : EqualOn C R S) (d : Separate C D) (v : Confined D M) :
    EqualOn C (Mᵀ*R*M) S := by
  intro i j p q
  rw [Matrix.mul_apply]
  simp [v.column (d j q),one_apply,v.entry (d i p),a _ _ p q]

theorem Hollow.change (g : Hollow C R) (v : Confined C M) : Hollow C (Mᵀ*R*M) := by
  intro i p j
  rw [Matrix.mul_apply]
  simp [v.entry p,g _ p]

end
end FastLDMI.Tier.Trial
