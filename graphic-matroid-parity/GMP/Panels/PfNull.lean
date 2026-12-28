import GMP.Panels.PfMark

/-!
# The cofactor vector lies in the kernel

Expanding every cofactor about the same pinned row gives a
symmetric sum on ordered pairs of distinct neighbours.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

private theorem twice (a : Bit) : a + a = 0 := by revert a; decide

theorem cancel (U : Finset V) (f : V → V → Bit) (sym : ∀ x y, f x y = f y x) :
    (∑ x ∈ U, ∑ y ∈ U.erase x, f x y) = 0 := by
  let g (x y : V) := if y ≠ x then f x y else 0
  have eq (x : V) : (∑ y ∈ U.erase x, f x y) = ∑ y ∈ U, g x y := by
    have sub : U.erase x = U.filter (· ≠ x) := by ext; simp [and_comm]
    rw [sub,sum_filter]
  simp_rw [eq]
  rw [← sum_product']
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ _
    have e : g y x = g x y := by
      by_cases e : x = y
      · rw [e]
      · simp [g,e,Ne.symm e,sym y x]
    exact (congrArg (g x y + ·) e).trans (twice _)
  · rintro ⟨x,y⟩ _ nz e
    have eq : y = x := congrArg Prod.fst e
    exact nz (by simp [g,eq])
  · rintro ⟨x,y⟩ m
    exact mem_product.mpr (mem_product.mp m).symm
  · exact fun _ _ => rfl

variable [Fintype V]

theorem null (bi : Bipartite base t.A) (l : x ∈ U) :
    (∑ y ∈ U, bit t.A x y * co t U y) = 0 := by
  have diag : bit t.A x x = 0 :=
    GMP.Search.Physical.zero (fun adj => bi.flip adj rfl)
  rw [← sum_erase_add _ _ l,diag,zero_mul,add_zero]
  let S := U.erase x
  let f (y z : V) := bit t.A x y * bit t.A x z * value t ((S.erase y).erase z)
  have sym (y z) : f y z = f z y := by
    unfold f
    rw [mul_comm (bit t.A x y),erase_right_comm]
  refine Eq.trans ?_ (cancel S f sym)
  apply sum_congr rfl
  intro y my
  obtain ⟨ne,m⟩ := mem_erase.mp my
  have inX := mem_erase.mpr ⟨ne.symm,l⟩
  rw [co,ite_eq_left m,expand bi inX,erase_right_comm,mul_sum]
  exact sum_congr rfl (fun z _ => (mul_assoc _ _ _).symm)

theorem null_all (bi : Bipartite base t.A) (l : x ∈ U) :
    (∑ y, bit t.A x y * co t U y) = 0 := by
  refine Eq.trans ?_ (null bi l)
  exact (sum_subset (subset_univ _) (fun y _ off => by simp [off])).symm

end GMP.Panels.Pf
