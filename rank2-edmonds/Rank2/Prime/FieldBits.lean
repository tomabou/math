import Rank2.Prime.FullBinary
import Rank2.Prime.Project

/-! The normalized angle equation in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}
variable {c : K}

namespace Two
open scoped Classical

def slot (W : Cells m K) (r : Fin m → K) (i j : Fin m) := P W i j / r j
def weight (W : Cells m K) (r : Fin m → K) (i j : Fin m) :=
  1 - slot W r i j + slot W r j i
def Exact (W : Cells m K) (r t : Fin m → K) :=
  ∀ ⦃i j⦄, Edge W i j → t i - t j = weight W r i j

def β (W : Cells m K) (r t : Fin m → K) (i j : Fin m) :=
  if Edge W i j then slot W r i j + t i else slot W r j i + 1

theorem edge (ht : (2:K) = 0) (hm : Magnitude W r c) (e : Edge W i j) :
    H W i j = r i * r j / c :=
  (eq_div_iff hm.common).mpr (char_sq ht (hm.on e))

theorem far (ht : (2:K) = 0) (hm : Magnitude W r c) (hn : Far W i j) :
    R W i j = P W j i + r i := by
  have h : R W i j - P W j i = r i := char_sq ht (hm.off hn)
  linear_combination h

theorem wedge (ht : (2:K) = 0) (hm : Magnitude W r c) (hw : Standard W)
    (e : Edge W i k) (g : Edge W j k) (hn : Far W i j) :
    first W i j k = 0 ↔
      slot W r k i - slot W r k j + slot W r i j - slot W r j i = 1 := by
  rw [first,hw.reverse e,far ht hm hn,hw.swap j k,edge ht hm e,edge ht hm g]
  have hi := hm.site i
  have hj := hm.site j
  have hk := hm.site k
  have hc := hm.common
  unfold slot
  field_simp
  rw [mul_zero,mul_eq_zero,or_iff_right hk]
  constructor <;> intro h <;> linear_combination -h

theorem at_edge (e : Edge W i j) : β W r t i j = slot W r i j + t i := ite_eq_left e
theorem at_far (h : ¬ Edge W i j) : β W r t i j = slot W r j i + 1 := ite_eq_right h

theorem equations (ht : (2:K) = 0) (hm : Magnitude W r c) (hw : Standard W)
    (hc : Straight W) (he : Exact W r t) (hf : Wedges W) :
    Naji.Eqns (Edge W) (β W r t) 1 := by
  constructor
  · intro i j e
    have hh := he e
    rw [weight] at hh
    rw [at_edge e,at_edge (hw.back e)]
    linear_combination hh
  · intro i j k e n b
    have h : Far W i j := ⟨fun eq => b (eq ▸ e),not_not.mp n⟩
    have h' : Far W i k := ⟨fun eq => n (eq ▸ hw.back e),not_not.mp b⟩
    rw [at_far n,at_far b,slot,slot,hc.col h h' e]
  intro i j k n a b d
  have h : Far W i j := ⟨n,not_not.mp a⟩
  rw [at_edge (hw.back b),at_edge (hw.back d),at_far (mt hw.back a),at_far a]
  linear_combination (wedge ht hm hw b d h).mp (hf h b d)

end Two

end Rank2.Prime
