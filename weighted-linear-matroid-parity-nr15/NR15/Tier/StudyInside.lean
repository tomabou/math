import NR15.Tier.StudyBlock

/-! Erasing the contacts between top components changes neither
the wire equations nor their internal reduced matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ} {T : Board F I E V} {B : Matrix I I F} {p : I → ℤ}
  {S : I → Extended V → F} {a : I → I}

theorem paired_value (x y : Extended V → F) :
    x ⬝ᵥ (T.finish p B).mat *ᵥ y =
      x ⬝ᵥ (T.finish p 0).mat *ᵥ y + (x ∘ port T) ⬝ᵥ B *ᵥ (y ∘ port T) := by
  obtain ⟨b,x,rfl⟩ := Skew.split x
  obtain ⟨t,x,rfl⟩ := Skew.split x
  obtain ⟨c,y,rfl⟩ := Skew.split y
  obtain ⟨v,y,rfl⟩ := Skew.split y
  change cons b (cons t x) ⬝ᵥ stopper (T.mat + plug T.port B) 0 0 *ᵥ cons c (cons v y) =
    cons b (cons t x) ⬝ᵥ stopper (T.mat + plug T.port (0 : Matrix I I F)) 0 0 *ᵥ cons c (cons v y) +
      (x ∘ T.port) ⬝ᵥ B *ᵥ (y ∘ T.port)
  simp only [stopper_action,dot_cons,smul_zero,sub_zero,add_mulVec,dotProduct_add,
    plug_pairing,zero_mulVec,dotProduct_zero,add_zero,add_assoc]

theorem erased (i : Option E) (x : Extended V → F)
    (no : ∀ e k, T.names.extra e true ≠ T.port k) :
    ((T.finish p B).mat *ᵥ x) ((T.finish p B).names.extra i true) =
      ((T.finish p 0).mat *ᵥ x) ((T.finish p 0).names.extra i true) := by
  obtain ⟨b,x,rfl⟩ := Skew.split x
  obtain ⟨t,x,rfl⟩ := Skew.split x
  change (stopper (T.mat + plug T.port B) 0 0 *ᵥ cons b (cons t x)) _ =
    (stopper (T.mat + plug T.port (0 : Matrix I I F)) 0 0 *ᵥ cons b (cons t x)) _
  rw [stopper_action,stopper_action]
  cases i with
  | none => rfl
  | some e =>
    simp only [smul_zero,sub_zero]
    change ((T.mat + plug T.port B) *ᵥ x) (T.names.extra e true) =
      ((T.mat + plug T.port (0 : Matrix I I F)) *ᵥ x) (T.names.extra e true)
    apply sum_congr rfl
    intro l _
    simp only [Matrix.add_apply,plug_left (no e)]

theorem Solution.inside (q : Solution (T.finish p B) S)
    (no : ∀ e k, T.names.extra e true ≠ T.port k) : Solution (T.finish p 0) S :=
  ⟨q.basis,fun i => ⟨(q.clean i).1,fun e => by rw [← erased (B:=B) e _ no]; exact (q.clean i).2 _⟩⟩

theorem internal_value (off : ∀ i j, a i = a j → B i j = 0)
    (own : ∀ i j, view (port T) S i j ≠ 0 → a j = a i)
    {i k : I} (e : a i = a k) :
    kernel (T.finish p B) S i k = kernel (T.finish p 0) S i k := by
  rw [kernel,of_apply,kernel,of_apply,paired_value]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro j _
  by_cases g : view (port T) S i j = 0
  · exact mul_eq_zero_of_left g _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro l _
  by_cases u : view (port T) S k l = 0
  · exact mul_eq_zero_of_right _ u
  exact mul_eq_zero_of_left (off _ _ ((own _ _ g).trans (e.trans (own _ _ u).symm))) _

end NR15.Tier.Wire
