import Rank2.Prime.Type

/-! The homogeneous equation for squared interactions and defects. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

open scoped Classical

def ell (x : K) : Additive Kˣ :=
  if h : x = 0 then 0 else Additive.ofMul (Units.mk0 (x^2) (pow_ne_zero 2 h))

def kval (a : Additive Kˣ) : K := ↑(Additive.toMul a)
theorem kval_ne (a : Additive Kˣ) : kval a ≠ 0 := (Additive.toMul a).ne_zero
theorem kval_injective (K : Type) [Field K] : Function.Injective (kval (K := K)) :=
  fun _ _ he => Additive.toMul.injective (Units.ext he)
theorem kval_sum (a b : Additive Kˣ) : kval (a+b) = kval a * kval b :=
  Units.val_mul _ _
theorem kval_ell {x : K} (h : x ≠ 0) : kval (ell x) = x^2 := by
  rw [ell,dite_eq_right h]
  rfl

def Angles (W : Cells m K) := ∀ ⦃i j k⦄, Far W i j → Edge W i k → Edge W j k →
  angle W i j k = 0

def Lines (W : Cells m K) := ∀ ⦃i j k⦄, Far W i j → Far W i k → Edge W j k →
  gap W i j = gap W i k

def F2 (W : Cells m K) (i j : Fin m) :=
  if Edge W i j then H W i j else gap W i j

theorem F2_edge (he : Edge W i j) : F2 W i j = H W i j := ite_eq_left he
theorem F2_far (hn : Far W i j) : F2 W i j = gap W i j := ite_eq_right (fun he => he hn.2)

theorem log_law (hw : Standard W) (hf : Full W) (hl : Lines W) (ha : Angles W) :
    Naji.Eqns (Edge W) (fun i j => ell (F2 W i j)) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i j e
    apply sub_eq_zero.mpr
    apply kval_injective K
    rw [F2_edge e,F2_edge (hw.back e),kval_ell e,kval_ell (hw.back e),hw.swap i j,neg_sq]
  · intro i j k e hi hj
    have hn : Far W i j := ⟨fun h => hj (h ▸ e),not_not.mp hi⟩
    have hm : Far W i k := ⟨fun h => hi (h ▸ hw.back e),not_not.mp hj⟩
    rw [F2_far hn,F2_far hm,hl hn hm e]
  intro i j k ne hn e f
  have h : Far W i j := ⟨ne,not_not.mp hn⟩
  have hv : ell (F2 W k i) + ell (F2 W j i) = ell (F2 W k j) + ell (F2 W i j) := by
    apply kval_injective K
    rw [F2_edge (hw.back e),F2_edge (hw.back f),F2_far h,F2_far (hw.sym h),kval_sum,kval_sum,
      kval_ell (hw.back e),kval_ell (hw.back f),kval_ell (hf h),kval_ell (hf (hw.sym h)),
      hw.swap i k,hw.swap j k,neg_sq,neg_sq,←mul_pow,←mul_pow,
      eq_neg_of_add_eq_zero_left (ha h e f),neg_sq]
  rw [sub_add_eq_add_sub,hv,add_sub_cancel_left,sub_self]

structure Squared (W : Cells m K) (u : Fin m → K) (v : K) : Prop where
  site : ∀ i, u i ≠ 0
  common : v ≠ 0
  gapSq : ∀ ⦃i j⦄, Far W i j → gap W i j ^ 2 = u i
  edgeSq : ∀ ⦃i j⦄, Edge W i j → H W i j ^ 2 = u i * u j * v

structure Magnitude (W : Cells m K) (u : Fin m → K) (c : K) : Prop where
  site : ∀ i, u i ≠ 0
  common : c ≠ 0
  off : ∀ ⦃i j⦄, Far W i j → gap W i j ^ 2 = u i ^ 2
  on : ∀ ⦃i j⦄, Edge W i j → (H W i j * c) ^ 2 = (u i * u j) ^ 2

theorem squared (hh : Naji.Homogeneous) (hg : Naji.Prime (Edge W))
    (hw : Standard W) (hf : Full W) (hl : Lines W) (ha : Angles W) :
    ∃ u v, Squared W u v := by
  obtain ⟨u,v,off,on⟩ := hh hg (log_law hw hf hl ha)
  refine ⟨fun i => kval (u i),kval v,fun _ => kval_ne _,kval_ne _,?_,?_⟩
  · intro i j hn
    have hr : ell (F2 W i j) = u i := off i j hn.1 (fun e => e hn.2)
    rw [←hr,F2_far hn,kval_ell (hf hn)]
  · intro i j e
    have hr : ell (F2 W i j) = u i + u j + v := on i j e
    rw [←kval_sum,←kval_sum,←hr,F2_edge e,kval_ell e]

def coefficient (W : Cells m K) (a : Fin m → K) (i j : Fin m) :=
  a i * a j / H W i j

theorem Squared.magnitude {u r : Fin m → K} {v : K} (hs : Squared W u v)
    (h : ∀ i, r i ^ 2 = u i) (e : Edge W i j) :
    Magnitude W r (coefficient W r i j) := by
  have hu (k : Fin m) : r k ≠ 0 := fun hz => hs.site k (by rw [←h,hz,zero_pow (by decide)])
  refine ⟨hu,div_ne_zero (mul_ne_zero (hu i) (hu j)) e,
    fun i j hn => (hs.gapSq hn).trans (h i).symm,?_⟩
  intro k l he
  rw [coefficient,mul_pow,div_pow,mul_pow,mul_pow,hs.edgeSq e,hs.edgeSq he,h,h,h,h]
  have hi := hs.site i
  have hj := hs.site j
  have hv := hs.common
  field_simp

theorem magnitude (hh : Naji.Homogeneous) (hg : Naji.Prime (Edge W))
    (hw : Standard W) (hf : Full W) (hl : Lines W) (ha : Angles W)
    {f : Fin m → Fin m} (hn : ∀ i, Far W i (f i)) (e : Edge W i j) :
    Magnitude W (fun i => gap W i (f i)) (coefficient W (fun i => gap W i (f i)) i j) := by
  obtain ⟨u,v,hs⟩ := squared hh hg hw hf hl ha
  exact hs.magnitude (fun i => hs.gapSq (hn i)) e

end Rank2.Prime
