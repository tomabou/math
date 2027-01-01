import FastLDMI.Arbor.Dual
import FastLDMI.Motion.Code.Scope

/-!
# Taking an indexed view of a region

Logical subregions of a persistent forest store are read using an
injection from any finite type. This lets a region pass to a nested
fiber without moving the stored scalar entries.
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar
variable {V U W I K : Type} {C D : V → Prop}
  {e : U → V} {f : W → V} {g : V → I}

structure Span (C : V → Prop) (e : U → V) : Prop where
  inj : Function.Injective e
  mem : ∀ i, C (e i)
  fill : ∀ j, C j → ∃ i, e i = j

namespace Span

theorem all (V : Type) : Span (fun _ => True) (id : V → V) :=
  ⟨Function.injective_id,fun _ => trivial,fun j _ => ⟨j,rfl⟩⟩

theorem subtype (C : V → Prop) : Span C (Subtype.val : Subtype C → V) :=
  ⟨Subtype.val_injective,Subtype.property,fun j n => ⟨⟨j,n⟩,rfl⟩⟩

theorem fiber (a : Span C e) (g : V → I) (i : I) :
    Span (fun x => C x ∧ g x = i) (fun x : Part (g ∘ e) i => e x.val) := by
  refine ⟨a.inj.comp Subtype.val_injective,fun j => ⟨a.mem _,j.property⟩,?_⟩
  rintro j ⟨u,v⟩
  obtain ⟨j,rfl⟩ := a.fill j u
  exact ⟨⟨j,v⟩,rfl⟩

theorem equiv (a : Span C e) (b : Span C f) :
    ∃ p : U ≃ W, ∀ i, f (p i) = e i := by
  choose p u using fun i => b.fill (e i) (a.mem i)
  refine ⟨Equiv.ofBijective p ⟨fun i j h => a.inj ?_,?_⟩,u⟩
  · rw [← u,h,u]
  intro j
  obtain ⟨i,r⟩ := a.fill (f j) (b.mem j)
  exact ⟨i,b.inj ((u i).trans r)⟩

theorem change (a : Span C e) (h : ∀ x, C x ↔ D x) : Span D e := by
  rwa [← show C = D from funext fun i => propext (h i)]

variable [Fintype V] [Fintype U] [Field K]

theorem sum (a : Span C e) (r : V → K) (z : ∀ x, ¬C x → r x = 0) :
    ∑ i, r (e i) = ∑ i, r i := by
  classical
  rw [← sum_image a.inj.injOn]
  apply Finset.sum_subset (subset_univ _)
  intro j _ n
  exact z _ (fun t => n (by obtain ⟨i,rfl⟩ := a.fill j t; exact mem_image_of_mem _ (mem_univ _)))

theorem mat (a : Span C e) {M N : Matrix V V K}
    (z : ∀ i k j, C i → ¬C k → C j → M i k * N k j = 0) :
    (M*N).submatrix e e = M.submatrix e e * N.submatrix e e := by
  ext i j
  exact (a.sum (fun k => M (e i) k * N k (e j)) (fun k t => z _ _ _ (a.mem _) t (a.mem _))).symm

end Span

variable [Fintype V] [Fintype U] [Field K]
  {M N B : Matrix V V K}

def Borderless (C : V → Prop) (M : Matrix V V K) :=
  ∀ ⦃i j⦄, M i j ≠ 0 → (C i ↔ C j)

namespace Borderless
variable (p : Borderless C M)
include p

omit [Fintype V] in
theorem tr : Borderless C Mᵀ := fun _ _ t => (p (show M _ _ ≠ 0 from t)).symm

theorem mul (r : Borderless C N) : Borderless C (M*N) := by
  intro i j n
  by_contra v
  refine n (sum_eq_zero fun k _ => ?_)
  by_contra t
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp t
  exact v ((p x).trans (r y))

theorem inv [DecidableEq V] : Borderless C M⁻¹ := by
  have t : LocalTo C M := fun {_ _} n => propext (p n)
  exact fun _ _ n => Iff.of_eq (t.inv n)

theorem left (a : Span C e) (N : Matrix V V K) :
    (M*N).submatrix e e = M.submatrix e e * N.submatrix e e := by
  apply a.mat
  intro i k j x y _
  rw [show M i k = 0 by by_contra u; exact y ((p u).mp x),zero_mul]

theorem right (a : Span C e) (N : Matrix V V K) :
    (N*M).submatrix e e = N.submatrix e e * M.submatrix e e := by
  apply a.mat
  intro i k j _ y x
  rw [show M k j = 0 by by_contra u; exact y ((p u).mpr x),mul_zero]

theorem sub_inv [DecidableEq V] [DecidableEq U] (a : Span C e) (u : IsUnit M.det) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  apply Matrix.inv_eq_right_inv
  rw [← p.left a,mul_nonsing_inv _ u]
  ext i j
  simp [Matrix.one_apply,a.inj.eq_iff]

theorem unit [DecidableEq V] [DecidableEq U] (a : Span C e) (u : IsUnit M.det) :
    IsUnit (M.submatrix e e).det := by
  apply IsUnit.of_mul_eq_one _ (b := (M⁻¹.submatrix e e).det)
  rw [← det_mul,← p.left a,mul_nonsing_inv _ u,show (1 : Matrix V V K).submatrix e e = 1 by
    ext i j; simp [Matrix.one_apply,a.inj.eq_iff],det_one]

theorem sub_basis [DecidableEq V] [DecidableEq U] (a : Span C e) (u : IsUnit M.det)
    (B : Matrix V V K) :
    (Table.inBasis M B).submatrix e e =
      Table.inBasis (M.submatrix e e) (B.submatrix e e) := by
  rw [Table.inBasis,Table.inBasis,p.sub_inv a u,p.inv.right a,p.inv.tr.left a]; rfl

end Borderless
end FastLDMI.Arbor
