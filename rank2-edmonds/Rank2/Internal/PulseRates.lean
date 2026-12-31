import Rank2.Internal.PulseSample

/-! On a prime graph the ratios of two full charts obey the homogeneous
Naji equations over the multiplicative group, with no squaring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}

open scoped Classical

def log (x : K) : Additive Kˣ :=
  if h : x = 0 then 0 else Additive.ofMul (Units.mk0 x h)

def read (a : Additive Kˣ) : K := ↑a.toMul

theorem nz (a : Additive Kˣ) : read a ≠ 0 := a.toMul.ne_zero

theorem injective (K : Type) [Field K] : Function.Injective (read (K := K)) :=
  fun _ _ e => Additive.toMul.injective (Units.ext e)

theorem read_log (h : x ≠ 0) : read (log x) = x := by
  rw [log,dite_eq_right h]
  rfl

theorem read_sum (a b : Additive Kˣ) : read (a+b) = read a * read b :=
  Units.val_mul _ _

def rate (W Z : Cells m K) (i j : Fin m) :=
  if Edge W i j then log (H Z i j / H W i j)
  else log (gap Z i j / gap W i j)

theorem onEdge (e : Edge W i j) (e' : Edge Z i j) :
    read (rate W Z i j) = H Z i j / H W i j := by
  rw [rate,ite_eq_left e,read_log (div_ne_zero e' e)]

theorem offEdge (h : Full W) (h' : Full Z) (e : Far W i j) (e' : Far Z i j) :
    read (rate W Z i j) = gap Z i j / gap W i j := by
  rw [rate,ite_eq_right (fun he => he e.2),read_log (div_ne_zero (h' e') (h e))]

theorem far_eq (he : Edge W = Edge D) : Far W = Far D := by
  ext p q
  have hh (W : Cells m K) : Far W p q ↔ p ≠ q ∧ ¬Edge W p q := by simp [Far,Edge]
  have hh' : Far D p q ↔ p ≠ q ∧ ¬Edge D p q := by simp [Far,Edge]
  rw [hh,hh',he]

theorem transpose_far (h : Standard W) (hn : Far W i j) : Far W j i :=
  ⟨hn.1.symm,h.noEdge hn.2⟩

theorem angle (hw : Silent W (Support.all m))
    (e : Edge W i k) (f : Edge W j k) (hn : Far W i j) :
    H W k i * gap W j i = -(H W k j * gap W i j) := by
  rw [hw.standard.swap i k,hw.standard.swap j k]
  have hh : H W i k * gap W j i + H W j k * gap W i j = 0 :=
    hw.angle_zero rfl rfl rfl hn.2 e f
  linear_combination -hh

theorem homogeneous (hw : Silent W (Support.all m)) (hz : Silent Z (Support.all m))
    (hf : Full W) (hf' : Full Z) (he : Edge W = Edge Z) :
    Naji.Eqns (Edge W) (rate W Z) 0 := by
  have h := hw.standard
  have h' := hz.standard
  refine ⟨?_,?_,?_⟩
  · intro i j e
    have f : Edge Z i j := he ▸ e
    apply sub_eq_zero.mpr
    apply injective K
    rw [onEdge e f,onEdge (h.back e) (h'.back f),h.swap i j,h'.swap i j,neg_div_neg_eq]
  · intro i j k e hi hj
    have f : Edge Z j k := he ▸ e
    rw [rate,rate,ite_eq_right hi,ite_eq_right hj,hw.line_eq rfl rfl rfl (not_not.mp hi) (not_not.mp hj) e,
      hz.line_eq rfl rfl rfl (not_not.mp (show ¬Edge Z i j from he ▸ hi))
        (not_not.mp (show ¬Edge Z i k from he ▸ hj)) f]
  intro i j k ne no e f
  have hn : Far W i j := ⟨ne,not_not.mp no⟩
  have hn' : Far Z i j := far_eq he ▸ hn
  have e' : Edge Z i k := he ▸ e
  have f' : Edge Z j k := he ▸ f
  have hr : rate W Z k i + rate W Z j i = rate W Z k j + rate W Z i j := by
    apply injective K
    rw [read_sum,read_sum,onEdge (h.back e) (h'.back e'),onEdge (h.back f) (h'.back f'),
      offEdge hf hf' hn hn',offEdge hf hf' (transpose_far h hn) (transpose_far h' hn'),
      div_mul_div_comm,div_mul_div_comm,angle hw e f hn,angle hz e' f' hn',neg_div_neg_eq]
  linear_combination (norm := abel) hr

structure Rates (W Z : Cells m K) (r : Fin m → K) (c : K) : Prop where
  pos : ∀ i, r i ≠ 0
  nz : c ≠ 0
  far : ∀ ⦃i j⦄, Far W i j → gap Z i j = r i * gap W i j
  edge : ∀ ⦃i j⦄, Edge W i j → H Z i j = (r i * r j * c) * H W i j

theorem rates (hw : Silent W (Support.all m)) (hz : Silent Z (Support.all m))
    (hf : Full W) (hf' : Full Z) (he : Edge W = Edge Z) (hp : Naji.Prime (Edge W)) :
    ∃ r c, Rates W Z r c := by
  obtain ⟨r,c,off,on⟩ := Naji.homogeneous hp (homogeneous hw hz hf hf' he)
  refine ⟨fun i => read (r i),read c,fun _ => nz _,nz _,?_,?_⟩
  · intro i j hn
    rw [←off i j hn.1 (fun e => e hn.2),offEdge hf hf' hn (far_eq he ▸ hn),
      div_mul_cancel₀ _ (hf hn)]
  intro i j e
  rw [←read_sum,←read_sum,←on i j e,onEdge e (he ▸ e),div_mul_cancel₀ _ e]

end Rank2.Internal.Pulse
