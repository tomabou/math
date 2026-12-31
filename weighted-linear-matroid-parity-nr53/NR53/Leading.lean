import NR53.BundlePrice

/-! Recover responses in a leading-price system. Both the form and
the source are restricted. Any test supported at the compensating
price has exactly the same value for a balanced virtual selection. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p : I → ℤ} {z : I → F}

def leading (D : Family F I U) (p : I → ℤ) (a : ℤ) : Family F I U where
  B := tightMatrix p (matrixForm D.form)
  c i := if a + p i = 0 then D.c i else 0
  J := D.J
  form := tight_alt _ _
  dir := D.dir

def leadHubs (R : Hubs D H) (p : I → ℤ) (a : ℤ) : Hubs (leading D p a) H :=
  ⟨R.ofAxis,R.hub,R.tip,R.own,R.diff,R.cover,R.exists_tip,R.direction⟩

theorem leading_edge (D : Family F I U) (p : I → ℤ) (a : ℤ) (i j : I) :
    (leading D p a).B i j = if p i + p j = 0 then D.B i j else 0 := by
  simp only [leading,tightMatrix,of_apply,matrix_at]

structure Balanced (R : Hubs D H) (p : I → ℤ) (a : ℤ) : Prop where
  edge : ∀ i j, D.B i j ≠ 0 → 0 ≤ p i + p j
  input : ∀ i, D.c i ≠ 0 → 0 ≤ a + p i
  pair : ∀ i, pairPrice R p i = 0

namespace Balanced
variable {a : ℤ} (h : Balanced R p a)
include h

theorem contacts :
    Compatible p 0 (matrixForm D.form) (matrixForm (leading D p a).form) := by
  apply Legal.zero_slack
  intro i j e
  rw [matrix_at] at e
  exact ⟨h.edge _ _ e,zero_add _⟩

theorem priced : Priced p 0 a 0 (dotProductEquiv F I D.c)
    (dotProductEquiv F I (leading D p a).c) := by
  constructor
  · intro i e
    rw [dotProductEquiv_apply_apply,dot_axis] at e
    exact ⟨h.input i e,zero_add _⟩
  · intro i
    rw [dotProductEquiv_apply_apply,dot_axis,dotProductEquiv_apply_apply,dot_axis]
    rfl

theorem unchanged (u : ∀ i, z i ≠ 0 → p i = a) (T : Finset U) :
    (leadHubs R p a).success z T ↔ R.success z T := by
  have b : TestRow p 0 (-a) 0 z := fun i v => ⟨by simp [u _ v],rfl⟩
  have l : Exposure p 0 0 0 (bundle R T.toList) (bundle R T.toList) := by
    have e : ∀ i, pairPrice R (0 : I → ℤ) i = 0 := fun _ => zero_add _
    simpa only [h.pair,e,sum_const_zero] using bundle_price R p 0 T
  have e := (((l.contract h.contacts).cut_pair h.priced).cut_pair b.priced).scalar.2
  have m (s : List U) : bundle (leadHubs R p a) s = bundle R s := by
    induction s with
    | nil => rfl
    | cons i s ih => rw [bundle,bundle,ih]; rfl
  rw [← read_bundle,← read_bundle,m,tested_eq,tested_eq,e]
  simp

theorem lift [Fintype U] (u : ∀ i, z i ≠ 0 → p i = a)
    (v : R.Blocks univ D.c z) :
    (leadHubs R p a).Blocks univ (leading D p a).c z :=
  fun T d q => v _ d ((h.unchanged u T).mp q)

end Balanced
end NR53.Wedge
