import NR53.Transport

/-! The space of predicted physical responses, and the linear tests
annihilating a single component. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {t : U → F} {k : H} {x z : I → F}

omit [DecidableEq I] in
theorem reflect_mem (T : (I → F) →ₗ[F] (I → F)) (h : Function.Injective T)
    (S : Submodule F (I → F)) (a : ∀ x ∈ S, T x ∈ S)
    (b : T x ∈ S) : x ∈ S := by
  let L : S →ₗ[F] S := T.restrict a
  have q : Function.Injective L := by
    intro u v e
    exact Subtype.ext (h (congrArg Subtype.val e))
  obtain ⟨v,e⟩ := LinearMap.surjective_of_injective q ⟨T x,b⟩
  exact h (show T v.val = T x from congrArg Subtype.val e) ▸ v.property

namespace Hubs
theorem Line.zero (R : Hubs D H) (t : U → F) (k : H) : R.Line t k 0 :=
  ⟨⟨0,by rw [zero_smul]⟩,fun _ => rfl⟩

theorem cut_zero (R : Hubs D H) (t : U → F) (k : H) : R.cut t k 0 = 0 := by
  ext i; simp [cut]

theorem cut_sub (R : Hubs D H) (t : U → F) (k : H) (x z : I → F) :
    R.cut t k (x-z) = R.cut t k x - R.cut t k z := by
  ext i; simp only [cut,Pi.sub_apply]; split <;> simp

def lines (R : Hubs D H) (t : U → F) (k : H) : Submodule F (I → F) where
  carrier := {x | R.Line t k x}
  zero_mem' := Line.zero _ _ _
  add_mem' := fun a b => Line.add a b
  smul_mem' := fun d _ h => Line.smul h d

def predicted (R : Hubs D H) (t : U → F) : Submodule F (I → F) where
  carrier := {x | R.Target t x}
  zero_mem' := by
    change R.Target t 0
    exact ⟨fun k _ => by rw [cut_zero,zero_dotProduct],
      fun k _ => by rw [cut_zero]; exact Line.zero _ _ _⟩
  add_mem' := by
    intro x y a b
    exact ⟨fun k h => by rw [cut_add,add_dotProduct,a.1 k h,b.1 k h,add_zero],
      fun k h => by rw [cut_add]; exact (a.2 k h).add (b.2 k h)⟩
  smul_mem' := by
    intro d x a
    exact ⟨fun k h => by rw [cut_smul,smul_dotProduct,a.1 k h,smul_zero],
      fun k h => by rw [cut_smul]; exact (a.2 k h).smul d⟩

theorem Target.restrict (a : R.Target t x) (k : H) : R.Target t (R.cut t k x) := by
  have r (j) : R.cut t j (R.cut t k x) = if R.Linked t j k then R.cut t j x else 0 := by
    split
    next h => rw [h.cut,(R.localize _ _ _).eq,h.cut]
    next h => exact ((R.localize _ _ _).elsewhere (fun v => h v.symm)).eq
  exact ⟨fun j b => by rw [r]; split; exact a.1 _ b; rw [zero_dotProduct],
    fun j b => by rw [r]; split; exact a.2 _ b; exact Line.zero _ _ _⟩

theorem Target.remote (a : R.Target t x) (k : H) : R.Target t (x-R.cut t k x) :=
  (R.predicted t).sub_mem (show x ∈ R.predicted t from a) (a.restrict k)

theorem full_member [Infinite F] (g : D.Generic t) (b : R.Full t k) (p : R.Here t k x)
    (c : x ⬝ᵥ R.normal t k = 0) : R.Target t x := by
  have eq (l) (h : R.Linked t k l) : R.normal t l = R.normal t k := by
    have e : R.group t k = R.group t l := by
      ext i
      simpa [group] using (show R.Linked t k (R.tag i) ↔ R.Linked t l (R.tag i)
        from ⟨h.symm.trans,h.trans⟩)
    rw [normal,normal,outside,outside,e]
  constructor
  · intro l _
    by_cases h : R.Linked t k l
    · rw [eq l h,← h.cut,p.eq]; exact c
    · rw [(p.elsewhere h).eq,zero_dotProduct]
  · intro l h
    by_cases e : R.Linked t k l
    · exact (h ((e.full g).mp b)).elim
    · rw [(p.elsewhere e).eq]; exact Line.zero _ _ _

end Hubs
end NR53.Skew
