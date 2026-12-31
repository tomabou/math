import NR53.PopView
import NR53.Settlement

/-! A flagged length-zero pop has no effect on any original
price, including at an intersection of active parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

namespace Released
variable (z : Peel R s p h P o)
include z

theorem price (e : ∀ i, o (R.ofAxis i) → (h i).1 = 0) :
    startPrices z.pile (Wedge.home z.hubs) p = startPrices h (Wedge.home R) p := by
  funext i
  change originalPrice i (z.pin i) (p i) (z.pile i) = _
  by_cases q : o (R.ofAxis i)
  · have v := ((z.valid _).popped q).points
    have a : (Pile.top (h i)).2.1 = (z.pin i).val := v.head i rfl
    rw [startPrices,original_pop i _ _ _ (v.exists_at i rfl) a,Peel.pile,ite_eq_left q,e i q]
    simp [adjust]
  rw [Peel.pile,ite_eq_right q,(kept z q).1]; rfl

theorem valid (e : ∀ i, o (R.ofAxis i) → TrueBelow (h i))
    (b : ∀ i, ¬o (R.ofAxis i) → TrueDepth (h i)) (i : Fin n) : TrueDepth (z.pile i) := by
  rw [Peel.pile]
  split
  next q => exact (e i q).pop (((z.valid _).popped q).points.exists_at i rfl)
  next q => exact b i q

end Released
end NR53.Phys
