import Rank2.Prime.ChordShadow

/-! Signs of the interactions solve the binary Naji equations outside characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

structure Signed (W : Cells m K) (r : Fin m → K) (c : K) (f : Fin m → Fin m → ZMod 2) :
    Prop where
  site : ∀ i, r i ≠ 0
  common : c ≠ 0
  off : ∀ ⦃i j⦄, Far W i j → gap W i j = r i * sign K (f i j)
  on : ∀ ⦃i j⦄, Edge W i j → H W i j = (r i * r j / c) * sign K (f i j)

theorem signed (h : Magnitude W r c) : ∃ f, Signed W r c f := by
  have hh (i j : Fin m) : ∃ b, (Far W i j → gap W i j = r i * sign K b) ∧
      (Edge W i j → H W i j = (r i * r j / c) * sign K b) := by
    by_cases e : Edge W i j
    · have hs : H W i j ^ 2 = (r i * r j / c)^2 := by
        rw [div_pow,eq_div_iff (pow_ne_zero 2 h.common),←mul_pow,h.on e]
      obtain ⟨b,hb⟩ := sign_choose hs
      exact ⟨b,fun n => (e n.2).elim,fun _ => hb⟩
    by_cases hn : Far W i j
    · obtain ⟨b,hb⟩ := sign_choose (h.off hn)
      exact ⟨b,fun _ => hb,fun t => (e t).elim⟩
    exact ⟨0,fun t => (hn t).elim,fun t => (e t).elim⟩
  choose f h1 h2 using hh
  exact ⟨f,h.site,h.common,h1,h2⟩

namespace Signed
variable {f : Fin m → Fin m → ZMod 2}
variable (b : Signed W r c f)
include b

theorem edge (hw : Standard W) (ht : (2:K) ≠ 0) (e : Edge W i j) :
    f i j - f j i = 1 := by
  apply Naji.bit_ne.mpr
  intro he
  have h : H W i j = H W j i := by
    rw [b.on e,b.on (hw.back e),he,mul_comm (r i)]
  rw [hw.swap i j] at h
  exact mul_ne_zero ht e (by linear_combination h)

theorem line (hw : Standard W) (ht : (2:K) ≠ 0) (hl : Lines W)
    (e : Edge W j k) (h : ¬ Edge W i j) (h' : ¬ Edge W i k) :
    f i j = f i k := by
  have n : Far W i j := ⟨fun eq => h' (eq ▸ e),not_not.mp h⟩
  have n' : Far W i k := ⟨fun eq => h (eq ▸ hw.back e),not_not.mp h'⟩
  have he := hl n n' e
  rw [b.off n,b.off n'] at he
  exact sign_unique ht (mul_left_cancel₀ (b.site i) he)

theorem wedge (hw : Standard W) (ht : (2:K) ≠ 0) (ha : Angles W)
    (hn : i ≠ j) (h : ¬ Edge W i j) (e : Edge W i k) (g : Edge W j k) :
    f k i - f k j + f j i - f i j = 1 := by
  have n : Far W i j := ⟨hn,not_not.mp h⟩
  have he := ha n e g
  rw [angle,hw.swap k i,hw.swap k j,b.on (hw.back e),b.on (hw.back g),b.off n,
    b.off (hw.sym n)] at he
  have ht' : sign K (f k i + f j i) + sign K (f k j + f i j) = 0 := by
    apply mul_left_cancel₀ (div_ne_zero
      (mul_ne_zero (mul_ne_zero (b.site i) (b.site j)) (b.site k)) b.common)
    rw [sign_add,sign_add]
    linear_combination -he
  have hu : f k i + f j i ≠ f k j + f i j := by
    intro h
    rw [h,←two_mul] at ht'
    exact mul_ne_zero ht (sign_live K _) ht'
  rw [show f k i - f k j + f j i - f i j =
      (f k i + f j i) - (f k j + f i j) by abel]
  exact Naji.bit_ne.mpr hu

theorem valid (hw : Standard W) (ht : (2:K) ≠ 0) (hl : Lines W) (ha : Angles W) :
    Naji.Eqns (Edge W) f 1 :=
  ⟨fun e => b.edge hw ht e,fun e h h' => b.line hw ht hl e h h',
    fun n h e g => b.wedge hw ht ha n h e g⟩


theorem adjust_word (hg : Naji.Prime (Edge W)) (hh : Naji.Homogeneous)
    (hf : Naji.Eqns (Edge W) f 1) (hw : Naji.Word (Edge W) w) :
    ∃ r' c', Orientation W w r' c' := by
  have he := hf.sub (Chord.valid hw)
  rw [sub_self] at he
  obtain ⟨u,y,off,on⟩ := hh hg he
  refine ⟨fun i => r i * sign K (u i),c * sign K y,hw,
    fun i => mul_ne_zero (b.site i) (sign_live K _),
    mul_ne_zero b.common (sign_live K _),?_,?_⟩
  · intro i j hn
    have ht := sub_eq_iff_eq_add.mp (off i j hn.1 (fun h => h hn.2))
    rw [b.off hn,ht,sign_add,mul_assoc]
  intro i j e
  have ht := sub_eq_iff_eq_add.mp (on i j e)
  rw [b.on e,ht,sign_add,sign_add,sign_add]
  have hy := sign_live K y
  have hc := b.common
  field_simp
  rw [sign_sq]
  ring

end Signed

theorem orientation (hg : Naji.Prime (Edge W)) (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (hw : Standard W) (ht : (2:K) ≠ 0) (hl : Lines W) (ha : Angles W)
    (hm : Magnitude W r c) : ∃ w r' c', Orientation W w r' c' := by
  obtain ⟨f,b⟩ := signed hm
  have h := b.valid hw ht hl ha
  obtain ⟨w,hx⟩ := hc hg h
  exact ⟨w,b.adjust_word hg hh h hx⟩


end Chord

end Rank2.Prime
