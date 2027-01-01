import FastLDMI.Tier.Scope
import FastLDMI.World.Chart

/-!
# Local changes on doubled coordinates

The map within a sealed component can contain swaps. Throughout a
forest layer the map is block diagonal until the exterior contacts are
applied. Taking a block commutes with both kinds of operation.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V} {a : W → U}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

abbrev slot : H V → V := Sum.elim id id

abbrev both (e : U → V) : H U → H V := Sum.map e e

def block (e : U → V) (M : Polar.Change V K) := M.submatrix (both e) (both e)

abbrev Local (g : V → I) (M : Polar.Change V K) := LocalTo (g ∘ slot) M

section
omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

@[simp] theorem spot (e : U → V) (x : H U) : slot (both e x) = e (slot x) := by
  cases x <;> rfl

theorem both_span (s : Span C e) : Span (C ∘ slot) (both e) := by
  refine ⟨?_,fun i => ?_,?_⟩
  · rintro (i|i) (j|j) b <;> simp [both,s.inj.eq_iff] at b ⊢ <;> exact b
  · rw [Function.comp_apply,spot]; exact s.mem _
  rintro (j|j) p
  · obtain ⟨i,rfl⟩ := s.fill j p; exact ⟨inl i,rfl⟩
  obtain ⟨i,rfl⟩ := s.fill j p; exact ⟨inr i,rfl⟩

omit [Field K] in
@[simp] theorem block_id (A : Polar.Change V K) : block id A = A := by
  have e : both (id : V → V) = id := by ext i; cases i <;> rfl
  rw [block,e]; rfl

omit [Field K] in
theorem block_block (a : W → U) (e : U → V) (A : Polar.Change V K) :
    block a (block e A) = block (e ∘ a) A := by
  have u : both e ∘ both a = both (e ∘ a) := by ext x; cases x <;> rfl
  simp only [block,submatrix_submatrix,u]

omit [Field K] in
theorem block_eq (h : Span C e)
    (f : ∀ i j, C (slot i) → C (slot j) → M i j = A i j) :
    block e M = block e A := by
  ext i j
  exact f _ _ ((both_span h).mem i) ((both_span h).mem j)

theorem Local.restrict (p : Local g M) (e : U → V) :
    Local (g ∘ e) (block e M) := by
  intro i j n
  have k := @p (both e i) (both e j) n
  simpa only [Function.comp_apply,spot] using k

theorem Local.outside (p : Local g M) (i : I) :
    Borderless ((fun j => g j = i) ∘ slot) M := p.border i

theorem Local.basis (p : LocalTo g L) [DecidableEq V] [Fintype V] :
    Local g (Polar.basis L) := by
  rintro (i|i) (j|j) n
  · exact @p i j n
  · exact (n rfl).elim
  · exact (n rfl).elim
  exact (p.inv (show L⁻¹ j i ≠ 0 from n)).symm

theorem Local.slide (p : LocalTo g B) [DecidableEq V] :
    Local g (Polar.slide B) := by
  rintro (i|i) (j|j) n
  · by_contra d
    have e : i ≠ j := fun x => d (congrArg g x)
    exact n (one_apply_ne e)
  · exact (n rfl).elim
  · exact @p i j n
  by_contra d
  have e : i ≠ j := fun x => d (congrArg g x)
  exact n (one_apply_ne e)

theorem Local.weave (p : Local g M) [DecidableEq I] :
    Bundle.weave g (fun i => block (Subtype.val : Part g i → V) M) = M := by
  ext x y
  induction x using allH g with
  | h i x =>
    induction y using allH g with
    | h j y =>
      by_cases d : j = i
      · subst j; rw [weave_at]; rfl
      rw [weave_off g _ d]
      have k : g (slot (here g i x)) = i := by cases x <;> rename_i r <;> exact r.property
      have l : g (slot (here g j y)) = j := by cases y <;> rename_i r <;> exact r.property
      exact (p.zero (by rw [Function.comp_apply,Function.comp_apply,k,l]; exact Ne.symm d)).symm

end

omit [DecidableEq V] [DecidableEq U] in
theorem block_left (v : Borderless (C ∘ slot) M) (s : Span C e) (A : Polar.Change V K) :
    block e (M * A) = block e M * block e A := v.left (both_span s) _

omit [DecidableEq V] [DecidableEq U] in
theorem block_right (v : Borderless (C ∘ slot) A) (s : Span C e) (M : Polar.Change V K) :
    block e (M * A) = block e M * block e A := v.right (both_span s) _

theorem block_basis (p : Borderless C L) (s : Span C e) (u : IsUnit L.det) :
    block e (basis L) = basis (L.submatrix e e) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rfl
  · rfl
  change L⁻¹ (e j) (e i) = (L.submatrix e e)⁻¹ j i
  rw [p.sub_inv s u]; rfl

omit [Fintype V] [Fintype U] in
theorem block_slide (s : Span C e) (B : Matrix V V K) :
    block e (slide B) = slide (B.submatrix e e) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change (1 : Matrix V V K) (e i) (e j) = (1 : Matrix U U K) i j
    simp [one_apply,s.inj.eq_iff]
  · rfl
  · rfl
  change (1 : Matrix V V K) (e i) (e j) = (1 : Matrix U U K) i j
  simp [one_apply,s.inj.eq_iff]

end
end FastLDMI.Tier
