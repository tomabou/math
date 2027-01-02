import NR53.Strike
import NR53.ResidualMap

/-! A pair is admitted by two scalar pivot searches. Failure on the
second column also certifies dependence in the quotient. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}

theorem two_zero {a b u v x y : F} (hu : u ≠ 0) (hv : y - x/u*v ≠ 0)
    (e : a*u+b*v = 0) (f : a*x+b*y = 0) : a = 0 ∧ b = 0 := by
  have w : b*(y-x/u*v) = 0 := by
    calc
      _ = (a*x+b*y) - (x/u)*(a*u+b*v) := by
        rw [show x/u*(a*u+b*v) = a*x + b*(x/u*v) by
          rw [mul_add,← mul_assoc,show x/u*a*u = a*x by
            rw [mul_comm (x/u) a,mul_assoc,div_mul_cancel₀ _ hu]]
          ring]
        ring
      _ = 0 := by rw [f,e,mul_zero,sub_zero]
  have q := (mul_eq_zero.mp w).resolve_right hv
  rw [q,zero_mul,add_zero] at e
  exact ⟨(mul_eq_zero.mp e).resolve_right hu,q⟩

theorem Pivots.independent (z : Pivots E A i S l k) :
    Independent E A i (S \ (S.erase l).erase k) := by
  intro a b w
  exact two_zero z.a z.b (w _ (mem_sdiff.mpr ⟨z.left,by simp⟩))
    (w _ (mem_sdiff.mpr ⟨(mem_erase.mp z.right).2,by simp⟩))

theorem Pivots.live (z : Pivots E A i S l k) (h : Live A J S E) :
    Live A (insert i J) ((S.erase l).erase k) (second E A i l k) := by
  have t : (S.erase l).erase k ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨⟨(h.independent (z.fresh h) t).mpr z.independent,?_⟩,?_,?_⟩
  · rw [card_insert_of_notMem (z.fresh h)]
    have := z.count;have := h.completed.2;omega
  · intro s m q w c
    exact (z.zero h s q w c).resolve_right (not_not.mpr (t m))
  · intro s m j y
    exact (z.one h j y s).trans (h.one s (t m) j (t y))

theorem fail_first (h : Live A J S E) (m : i ∉ J)
    (z : ∀ s ∈ S, E s (A.col (i,false)) = 0) : ¬Free A (insert i J) := by
  intro a
  exact one_ne_zero (((h.add_iff m).mp a 1 0 (by intro s y;simp [z s y])).1)

theorem fail_second (h : Live A J S E) (m : i ∉ J)
    (u : E l (A.col (i,false)) ≠ 0)
    (z : ∀ s ∈ S.erase l, first E A i l s (A.col (i,true)) = 0) :
    ¬Free A (insert i J) := by
  intro a
  have b (s : Fin r) (w : s ∈ S) : first E A i l s (A.col (i,true)) = 0 := by
    by_cases e : s = l
    · subst s;rw [first,strike_apply,div_self u,one_mul,sub_self]
    exact z s (mem_erase.mpr ⟨e,w⟩)
  let c := -(E l (A.col (i,true)) / E l (A.col (i,false)))
  refine (one_ne_zero : (1:F) ≠ 0) (((h.add_iff m).mp a c 1 ?_).2)
  intro s w
  rw [← b s w,first,strike_apply]
  unfold c
  ring
end NR53.Ordinary.Greedy
