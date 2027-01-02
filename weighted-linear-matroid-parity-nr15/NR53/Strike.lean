import NR53.ResidualMap

/-! A pending pivot consists of one residual vector and a row ID.
The stored vectors act on each subsequent column in order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}

def strike (E : Coefs F r) (l : Fin r) (v : Fin r → F) : Coefs F r :=
  fun j => E j - (E j v / E l v) • E l

theorem strike_apply (l j : Fin r) (v w : Fin r → F) :
    strike E l v j w = E j w - E j v / E l v * E l w := rfl

theorem kills {v : Fin r → F} (a : E l v ≠ 0) (j : Fin r) : strike E l v j v = 0 := by
  rw [strike_apply,div_mul_cancel₀ _ a,sub_self]

theorem unchanged {w : Fin r → F} (a : E l w = 0) (j : Fin r) (v : Fin r → F) :
    strike E l v j w = E j w := by rw [strike_apply,a,mul_zero,sub_zero]

def first (E : Coefs F r) (A : Mat F r p) (i : Fin p) (l : Fin r) :=
  strike E l (A.col (i,false))

def second (E : Coefs F r) (A : Mat F r p) (i : Fin p) (l k : Fin r) :=
  strike (first E A i l) k (A.col (i,true))

structure Pivots (E : Coefs F r) (A : Mat F r p) (i : Fin p) (S : Selection r)
    (l k : Fin r) : Prop where
  left : l ∈ S
  right : k ∈ S.erase l
  a : E l (A.col (i,false)) ≠ 0
  b : first E A i l k (A.col (i,true)) ≠ 0

variable (z : Pivots E A i S l k)
include z

theorem Pivots.fresh (h : Live A J S E) : i ∉ J := fun u => z.a (h.zero l z.left _ u _)

theorem Pivots.count : ((S.erase l).erase k).card + 2 = S.card := by
  have := card_erase_add_one z.left
  have := card_erase_add_one z.right
  omega

theorem Pivots.zero (h : Live A J S E) (j : Fin r) (q : Fin p)
    (w : q ∈ insert i J) (b : Bool) :
    second E A i l k j (A.col (q,b)) = 0 ∨ j ∉ S := by
  by_cases t : j ∈ S
  · left
    obtain u|u := mem_insert.mp w
    · subst q;cases b
      · have c (s : Fin r) : first E A i l s (A.col (i,false)) = 0 := kills z.a s
        exact (unchanged (c k) _ _).trans (c j)
      · exact kills z.b _
    · have c (s : Fin r) (m : s ∈ S) : first E A i l s (A.col (q,b)) = 0 :=
        (unchanged (h.zero l z.left q u b) s _).trans (h.zero s m q u b)
      exact (unchanged (c k (mem_erase.mp z.right).2) _ _).trans (c j t)
  · exact Or.inr t

theorem Pivots.one (h : Live A J S E) (j : Fin r) (u : j ∈ (S.erase l).erase k) (s : Fin r) :
    second E A i l k s (unit F j) = E s (unit F j) := by
  obtain ⟨n,y⟩ := mem_erase.mp u
  obtain ⟨m,x⟩ := mem_erase.mp y
  have a := h.one l z.left j x
  have b := h.one k (mem_erase.mp z.right).2 j x
  rw [ite_eq_right (Ne.symm m)] at a
  rw [ite_eq_right (Ne.symm n)] at b
  have c (t : Fin r) : first E A i l t (unit F j) = E t (unit F j) :=
    unchanged a t _
  exact (unchanged ((c k).trans b) _ _).trans (c s)

end NR53.Ordinary.Greedy
