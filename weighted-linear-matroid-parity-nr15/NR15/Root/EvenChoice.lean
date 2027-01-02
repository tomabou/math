import NR15.Root.Radical

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


theorem flat_of_even (a : Alt K) (n : ¬Nonsingular K S) (e : Even S.card) : Flat K S := by
  intro f
  obtain ⟨x,t,b⟩ := singular_iff.mp (mt nonsingular_iff.mpr n)
  have l (y) (m : Schur.block K S *ᵥ y = 0) (v : cut S f ⬝ᵥ y = 0) (q : y ≠ 0) :
      ∃ z, Rad K S z ∧ f ⬝ᵥ z = 0 ∧ z ≠ 0 := by
    have u := extend_on S y
    refine ⟨_,Rad.of_block u (by rw [cut_extend,m]),?_,?_⟩
    · rw [dot_cut u,cut_extend,v]
    intro w
    exact q (by rw [← cut_extend S y,w]; rfl)
  by_cases p : cut S f ⬝ᵥ x = 0
  · exact l _ t p b
  have d : Alt (Schur.block K S) := a.pull _
  obtain ⟨z,m,u⟩ := (d.border (cut S f)).odd_kernel (by
    rw [Fintype.card_option,Fintype.card_coe]; exact e.add_odd odd_one)
  obtain ⟨q,y,rfl⟩ := split z
  rw [action,cons_eq_zero,sub_eq_zero] at m
  have r := d.annihilate t y
  rw [m.2,dotProduct_smul,dotProduct_comm,smul_eq_mul] at r
  have z := (mul_eq_zero.mp r).resolve_right p
  exact l _ (m.2.trans (by rw [z,zero_smul])) m.1 (fun w => u (cons_eq_zero.mpr ⟨z,w⟩))

theorem even_choice (y : ∀ i, h (h i) = h i) (g : Path.Choice h id S) : Even S.card := by
  let D := S.image h
  have a (i) (m : i ∈ D) : (S.filter (fun j => h j = i)).card = 2 := by
    obtain ⟨u,v,rfl⟩ := mem_image.mp m
    obtain ⟨j,b,d,w⟩ := g u v
    have e : S.filter (fun k => h k = h u) = {h u,j} := by
      ext k
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · exact fun q => (w _ q.2).mp q.1
      intro p
      have l : h k = h u := by rcases p with rfl|rfl; exact y u; exact b
      exact ⟨(w _ l).mpr p,l⟩
    rw [e]; exact card_pair (Ne.symm d)
  rw [card_eq_sum_card_fiberwise (f:=h) (t:=D) (fun _ => mem_image_of_mem h),
    sum_congr rfl a,sum_const,nsmul_eq_mul]
  exact even_two.mul_left _

theorem flat_choice (g : DNS.Spine.Stars K h) (c : Path.Choice h id S) (m : S.Nonempty) :
    Flat K S := flat_of_even g.form (g.fresh _ c m) (even_choice g.idem c)

end NR15.Root.Flag
