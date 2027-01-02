import NR53.WideLabOdd

/-! D.6. At a cut, reading the current provisional pivot just removes its flip. The only remaining mandatory axis is the initial pivot, whose row gives the odd test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}
variable {z z' : I} {W X Y : List I}
  {P₀ P₁ : (I → F) →ₗ[F] (I → F)}

def cutForm (a z : I) (M : Iso) (Z : Form F (I → F)) (B : Op) :=
  includeOld B (inserted a z (Z.pull M.toLinearMap))

/-! D.6. Restrictions of bilinear forms below a cut. Deleting the two added positions deletes a row and column of the pulled-back correction only. -/
section
variable {T : Set I} {w₀ : I → F}

def supported (L : Set I) (v : I → F) := ∀ i ∉ L, v i = 0

theorem supported.basis (h : i ∈ L) : supported L (axis F i) := by
  intro j e
  have x : j ≠ i := by rintro rfl;exact e h
  simp [axis,x]

theorem old_supported (r : Confined B L) (h : i ∈ L) : supported L (mat B (axis F i)) := by
  intro j e
  have g : OnAxes L (gen F (axis F i)) := by
    have t := (OnAxes.unit (F:=F) (S:=L)).left h
    rwa [mul_one] at t
  change (vac (B 1))⁻¹ * vac (cut (coord F j) (B (gen F (axis F i)))) = 0
  rw [cut_miss (r.inside (Set.Subset.refl _) g) e,map_zero,mul_zero]

theorem Compact.supported (r : Compact L T p s a b M Z G)
    (m : Deferred.supported L v) : Deferred.supported L (M v) := by
  intro j e
  rw [r.sparse j (fun t => e (r.marks t)),m j e]

theorem supported.zero (m : supported L v) (n : supported L w₀)
    (z : ∀ i ∈ L, ∀ j ∈ L, A.val (axis F i) (axis F j) = 0) :
    A.val v w₀ = 0 := by
  rw [Contacts.coordinates,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases h : i ∈ L
  · rw [mulVec,dotProduct]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    by_cases e : j ∈ L
    · exact mul_eq_zero_of_left (z i h j e) _
    exact mul_eq_zero_of_right _ (n j e)
  rw [m i h,zero_mul]

theorem slot_erase (h : a ≠ z) (m : v z = 0) :
    slot F a z v = v - v a • axis F a := by
  simp [slot,kick_apply,coord,m,axis,Ne.symm h,sub_eq_add_neg]

theorem supported.slot (m : supported L v) (h : a ∈ L) (o : z ∉ L) :
    supported L (Deferred.slot F a z v) := by
  rw [slot_erase (a:=a) (z:=z) (fun e => o (e ▸ h)) (m z o)]
  intro i e
  have u : i ≠ a := by rintro rfl;exact e h
  simp [axis,m i e,u]

theorem old_slot (r : Confined B L) (h : a ∈ L)
    (o : z ∉ L) (e : i ∈ insert z L) : supported L (slot F a z (mat B (axis F i))) := by
  rcases e with u|u
  · subst i
    rw [old_axis r o,slot_at (b:=a) (z:=z) (fun v => o (v ▸ h))]
    exact supported.basis h
  exact (old_supported r u).slot h o

theorem arc_clear (a : I) (f : Dual F (I → F)) (m : v a = 0) (n : w₀ a = 0) :
    (arc a f).val v w₀ = 0 := by
  simp [arc_val,coord,m,n]

theorem erase_pair (m : v z = 0) (n : w₀ z = 0) (h : a ≠ z) :
    (inserted a z A).val v w₀ = (without a A).val v w₀ := by
  change (arc z (coord F a)).val v w₀ + A.val (slot F a z v) (slot F a z w₀) =
    A.val v w₀ - (arc a (A.val (axis F a))).val v w₀
  rw [arc_clear z _ m n,slot_erase h m,slot_erase h n,arc_val]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,A.alt]
  rw [A.skew v (axis F a)]
  change 0 + (A.val v w₀ - v a * A.val (axis F a) w₀ -
      w₀ a * (-A.val (axis F a) v - v a * 0)) =
    A.val v w₀ - (v a * A.val (axis F a) w₀ - A.val (axis F a) v * w₀ a)
  ring

end

end NR53.Wedge.Spin.Deferred
