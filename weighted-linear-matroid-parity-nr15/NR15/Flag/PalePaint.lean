import NR15.Flag.PaleFormula

/-! Many white pairs vanish by the response degree. This uses the
same signed grade as the physical chart, even in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

variable {C : Type} [Fintype C] {o : C → H} {stem : H → N} {v₀ : C → N → F}
  (left : ∀ i, s (stem (o i)) = -1)
  (right : ∀ i, solid s (-1) (v₀ i))
  (binary : ∀ i, s i = 1 ∨ s i = -1)
  (color : Compatible 0 s A A) (ray : Wedge.Priced 0 s 0 (-s j) d d)

include left right in
theorem whites (a : Choice o) :
    Exposure 0 s 0 (-2 * (a.val.card:ℤ)) (used stem v₀ a) (used stem v₀ a) := by
  have aux (l : List C) :
      Exposure 0 s 0 (-2 * (l.length:ℤ)) (l.map (letter o stem v₀)).prod
        (l.map (letter o stem v₀)).prod := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,mul_zero]
      exact .nil
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      refine (((Exposure.atom 0 s (stem (o i))).product (right i).expose).product ih).change
        (by simp) ?_
      simp only [left,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  simpa only [length_toList,used,product] using aux a.val.toList

include left right binary color ray

theorem alone (a : Choice o) (e : test A d (used stem v₀ a) ≠ 0) :
    a.val.card = 1 ∧ s j = -1 := by
  obtain ⟨i,g⟩ := Function.ne_iff.mp e
  have t := response_grade (whites left right a) ray color i g
  by_cases h : a.val.card = 0
  · have h₀ := card_eq_zero.mp h
    have q : used stem v₀ a = 1 := by simp [used,product,h₀]
    rw [q] at e
    simp [NR15.Tier.Tree.test,response] at e
  have := binary i
  have := binary j
  omega

theorem together (a : Choice o) {b : ℤ} (r : solid s b z) (k : b = 1 ∨ b = -1)
    (e : Heavy.update A d j (used stem v₀ a) z ≠ 0) :
    a.val.card = 0 ∨ a.val.card = 1 ∧ b = 1 := by
  obtain ⟨i,g⟩ := Function.ne_iff.mp e
  have w := ((Exposure.atom 0 s j).product r.expose).product (whites left right a)
  have t := response_grade (w.change (by simp) rfl) ray color i g
  have := binary i
  omega
end NR15.Flag.Ordered.Pale
