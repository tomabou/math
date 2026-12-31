import Rank2.Prime.WeightCompare

/-! Instantiating the group laws by the unit group and by the additive field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}
variable {A : Type} [AddCommGroup A] {e : A} {f : Fin m → Fin m → A}

theorem kval_sub (x y : Additive Kˣ) : kval (x-y) = kval x / kval y := by
  rw [eq_div_iff (kval_ne _),←kval_sum,sub_add_cancel]

def repr (x : K) : Additive Kˣ :=
  if h : x = 0 then 0 else Additive.ofMul (Units.mk0 x h)

theorem repr_eq {x : K} (h : x ≠ 0) : kval (repr x) = x := by
  rw [repr,dite_eq_right h]; rfl

theorem repr_raw (hf : Full W) (i j : Fin m) :
    kval (repr (raw .full W i j)) = raw .full W i j := by
  apply repr_eq
  simp only [raw,F2]
  split
  · exact one_ne_zero
  next ne =>
    split
    · assumption
    · next h => exact hf ⟨ne,not_not.mp h⟩

theorem repr_edge (hw : Standard W) (g : Edge W i j) :
    raw .full W i j = H W i j := by
  rw [raw,ite_eq_right (Standard_ne hw g),F2_edge g]

theorem repr_far (g : Far W i j) :
    raw .full W i j = gap W i j := by
  rw [raw,ite_eq_right g.1,F2_far g]

theorem full_codes (hw : Standard W) (hs : Straight W) (hf : Full W) :
    Codes .full W (repr (-1)) (fun i j => repr (raw .full W i j)) kval := by
  have he : kval (repr (-1:K)) = -1 := repr_eq (neg_ne_zero.mpr one_ne_zero)
  refine ⟨⟨?_,?_,?_,?_⟩,kval_injective K,kval_sub,rfl,he,repr_raw hf⟩
  · apply kval_injective K
    rw [kval_sum,he,neg_mul_neg,one_mul]
    rfl
  · intro i j g
    apply kval_injective K
    rw [kval_sub,repr_raw hf,repr_raw hf,repr_edge hw g,repr_edge hw (hw.back g),he,
      div_eq_iff (hw.back g),hw.swap i j]
    ring
  · intro i j k hn hn' g
    rw [repr_far hn,repr_far hn',hs.ext hn hn' g]
  intro i j k p
  obtain ⟨hn,g,h⟩ := p
  rw [Valid,←(kval_injective K).eq_iff,kval_sub,kval_sum,kval_sub,he,repr_raw hf,
    repr_raw hf,repr_raw hf,repr_raw hf,repr_edge hw (hw.back g),repr_edge hw (hw.back h),
    repr_far hn,repr_far (hw.sym hn),div_eq_iff (hf hn),div_mul_eq_mul_div,
    div_eq_iff (hw.back h),hw.swap i k,hw.swap j k,angle]
  constructor <;> intro ha <;> linear_combination -ha

theorem unit_edge (g : Edge W i j) : raw .unit W i j = P W i j :=
  ite_eq_left g

theorem unit_far (g : Far W i j) : raw .unit W i j = P W j i :=
  ite_eq_right (fun e => e g.2)

theorem unit_codes (hw : Standard W) (hs : Straight W) (hu : Unitized W) :
    Codes .unit W 1 (raw .unit W) id := by
  refine ⟨⟨hu.two,?_,?_,?_⟩,Function.injective_id,fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩
  · intro i j g
    rw [unit_edge g,unit_edge (hw.back g)]
    linear_combination (hu.on g).2 - P W j i * hu.two
  · intro i j k hn hn' g
    rw [unit_far hn,unit_far hn',hs.col hn hn' g]
  intro i j k p
  obtain ⟨hn,g,h⟩ := p
  have he := hu.off hn
  rw [gap] at he
  rw [Valid,bridge hw g h,(hu.on g).1,(hu.on h).1,div_one,div_one,unit_edge (hw.back g),
    unit_edge (hw.back h),unit_far hn,unit_far (hw.sym hn)]
  constructor <;> intro ha
  · linear_combination ha + he
  linear_combination ha - he

def Representable (r : Rule) (W : Cells m K) :=
  ∃ (A : Type) (_ : AddCommGroup A) (e : A) (f : Fin m → Fin m → A) (g : A → K),
    Codes r W e f g

theorem representable (hw : Standard W) (hs : Straight W) (hr : r.Assumes W)
    (hn : r ≠ .half) : Representable r W := by
  cases r
  · exact ⟨_,_,_,_,_,full_codes hw hs hr⟩
  · exact ⟨_,_,_,_,_,unit_codes hw hs hr⟩
  exact (hn rfl).elim

end Weight

end Rank2.Prime
