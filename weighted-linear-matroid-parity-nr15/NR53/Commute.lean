import NR53.ExposedFamily

/-! Products of real outputs of distinct parts may be regrouped
without a sign. The proof includes characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F]
  {p s : I → ℤ} {P : H → FamilyOut F I} {S T : Set H} {w b u d : ℤ}
  {x y z t : Ext F (I → F)}

theorem Exposure.move_gen [DecidableEq I] (a : Exposure p s w b x y)
    (o : ∀ i, s i % 2 = 1) (v : I → F) :
    gen F v * x = if b % 2 = 0 then x * gen F v else -(x * gen F v) := by
  induction a with
  | nil => simp
  | zero => simp
  | add _ _ i j =>
    rw [mul_add,i,j,add_mul]
    split <;> simp [add_comm]
  | scale c _ ih =>
    rw [mul_smul_comm,ih,smul_mul_assoc]
    split <;> simp
  | up _ _ ih => exact ih
  | @left w b x y i _ ih =>
    rw [← mul_assoc,gen_swap,neg_mul,mul_assoc,ih]
    have := o i
    split_ifs <;> first | omega | simp [mul_assoc,basisElt]

theorem Exposure.central [DecidableEq I] (a : Exposure p s w b x y)
    (o : ∀ i, s i % 2 = 1) (e : b % 2 = 0) (z : Ext F (I → F)) :
    z * x = x * z := by
  induction z using Wedge.induction with
  | scalar r => exact Algebra.commutes r _
  | add v l hv hl => rw [add_mul,hv,hl,mul_add]
  | left v r h =>
    rw [mul_assoc,h,← mul_assoc,a.move_gen o,ite_eq_left e,mul_assoc]

theorem Join.weaken (h : Join P S w b x y) (a : S ⊆ T) : Join P T w b x y := by
  induction h generalizing T with
  | empty => exact .empty _
  | take u q _ e => exact .take (a u) q (e (Set.sdiff_subset_sdiff_left a))

theorem Join.attach (h : Join P S w b x y) (m : Join P T u d z t)
    (n : Disjoint S T) : Join P (S ∪ T) (w+u) (b+d) (x*z) (y*t) := by
  induction h with
  | empty => simp only [zero_add,one_mul]; exact m.weaken Set.subset_union_right
  | @take S k w b l j x y a c r q _ e =>
    rw [add_assoc,add_assoc,mul_assoc,mul_assoc]
    refine .take (Or.inl r) q ((e (n.mono_left Set.sdiff_subset)).weaken ?_)
    have v := Set.disjoint_left.mp n r
    grind

end NR53.Wedge
