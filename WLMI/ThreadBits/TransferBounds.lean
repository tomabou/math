import WLMI.ThreadBits.TransferPrice

/-! # One allowance shared by all lifts at all descendant sizes -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

namespace Transfer
variable {F : MM.Family a a a (a+a+d)}

theorem unit_le (F : MM.Family a a a (a+a+d)) (h : C.g.loss ≤ i) (hs : s ≤ n) (hb : b ≤ u) :
    Product.fee C F.rule s b ≤ unitPrice F n u i := by
  unfold Product.fee unitPrice
  gcongr

theorem inverse_le (F : MM.Family a a a (a+a+d)) (h : C.g.loss ≤ i) (hs : s ≤ n) (hb : b ≤ u) :
    Inverse.price C F s b ≤ inversePrice F n u i := by
  unfold Inverse.price inversePrice
  dsimp only
  apply unit_le F h (Nat.mul_le_mul_left _ hs)
  unfold Inverse.cap Inverse.width PivotBits.budget
  gcongr

theorem dense_le (h : Roots C O i) (hn : n ≤ 578*i) :
    Dense.charge C (Dense.fee C F n) (heightAt C O i) i ≤ densePrice F i := by
  have hl := h.loss
  have hb := h.size
  have hm : Dense.mix C (heightAt C O i) i ≤ ceiling i + i + i + 1 := by
    unfold Dense.mix ceiling
    gcongr
  exact max_le_max le_rfl (max_le_max (inverse_le F hl hn hm) (unit_le F hl hn hm))


theorem dense_fee_le (h : Roots C O i) (hn : n ≤ 578*i) :
    Dense.fee C F n (heightAt C O i) ≤ densePrice F i := by
  have hb : heightAt C O i ≤ ceiling i + i + i + 1 :=
    h.size.trans (by change ceiling i ≤ _; omega)
  exact (max_le_max (inverse_le F h.loss hn hb) (unit_le F h.loss hn hb)).trans (le_max_right ..)

theorem product_le (h : Roots C O i) (hn : n ≤ 578*i) :
    Product.fee C F.rule n (heightAt C O i) ≤ densePrice F i :=
  (le_max_right ..).trans (dense_fee_le h hn)

theorem scale_le (h : C.g.loss ≤ i) (hb : b ≤ u) (hc : c ≤ j) :
    Wide.scaledBits C b c ≤ shifted u j i := by
  unfold Wide.scaledBits Wide.deltaBits shifted
  gcongr

theorem duo_le (F : MM.Family a a a (a+a+d)) (h : C.g.loss ≤ i) (hn : n ≤ dim i)
    (hr : r ≤ dim i) (hb : b ≤ s) (hc : c ≤ u) :
    Woodbury.fee C F (r+r) n b c ≤ duoPrice F s u i := by
  have hh := Nat.add_le_add hr hr
  refine max_le_max (unit_le F h hh hb) (inverse_le F h hh ?_)
  unfold Woodbury.coreBits; gcongr

theorem board_le (h : Roots C O i) (hn : n ≤ 578*i) :
    Wide.boardBits C n r (heightAt C O i) i ≤ board i := by
  have hb : heightAt C O i ≤ ceiling i := h.size
  have hl := h.loss
  have hs := scale_le hl hb (le_refl i)
  have hr := h.rank
  unfold Wide.boardBits Wide.panel Woodbury.resultBits Woodbury.coreBits board dim
  dsimp only
  gcongr


theorem reply_le (h : Roots C O i) (hn : n ≤ 578*i) :
    Wide.replyBits C n r (heightAt C O i) i ≤ replyHeight i := by
  have hb := board_le h hn
  have hl := h.loss
  have hr := h.rank
  unfold Wide.replyBits Wide.trimBits replyHeight dim
  dsimp only
  gcongr

theorem wide_le (h : Roots C O i) (hn : n ≤ 578*i) :
    wideFee C F O i n ≤ widePrice F i := by
  have hr := h.rank
  have hl := h.loss
  have hb : heightAt C O i ≤ ceiling i := h.size
  have hs := scale_le hl hb (le_refl i)
  have hd := board_le h hn
  have hh := Nat.add_le_add hr hr
  have hy := reply_le h hn
  refine max_le_max (max_le_max le_rfl (max_le_max ?_ (Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_))) ?_
  · exact max_le_max hb (duo_le F hl hn hr hb hs)
  · exact max_le_max hb (duo_le F hl hn hr
      (Nat.add_le_add (Nat.add_le_add hb le_rfl) hl)
      (Nat.add_le_add (Nat.add_le_add hs le_rfl) hl))
  · exact max_le_max (max_le_max hd (inverse_le F hl hh hd)) (unit_le F hl hh hd)
  · have hz := scale_le hl hy (Nat.add_le_add (le_refl (i+i)) hl)
    exact max_le_max hy (duo_le F hl hn hr
      (Nat.add_le_add (Nat.add_le_add hy (Nat.add_le_add hy le_rfl)) hl)
      (Nat.add_le_add (Nat.add_le_add hz le_rfl) hl))

end Transfer
end WLMI.ThreadBits
