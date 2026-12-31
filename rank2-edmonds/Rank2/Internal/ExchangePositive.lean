import Rank2.Internal.ExchangeZero

/-! Exchanging a representative on the positive side. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

open scoped Classical

theorem spread {L : Type} (hp : Naji.Prime (Edge W)) (f : Fin m → L) (p : Fin m → Prop)
    (h : ∀ i j, Far W i t → Far W j t → Edge W i j → f i = f j)
    (h₁ : ∀ i j, Far W i t → Edge W j t → H W i j = 0 → p i)
    (h₂ : ∀ i j, Far W i t → Edge W j t → Edge W i j → (p i ↔ f i = f j))
    (hi : Far W i t) : p i := by
  obtain ⟨a,ha,hf,⟨j,e,g⟩,⟨k,v,w⟩⟩ := outside hp f h hi
  by_cases he : H W i j = 0
  · exact h₁ i j hi e he
  exact (h₂ i j hi e he).mpr (hf.symm.trans ((h₂ a j ha e g).mp (h₁ a k ha v w)))

def weight (W Z : Cells m K) (t i : Fin m) :=
  if H W i t = 0 then gap Z t i / gap W t i else amount W Z t i

theorem near_weight (e : Edge W i t) : weight W Z t i = amount W Z t i := ite_eq_right e
theorem far_weight (e : H W i t = 0) :
    weight W Z t i = gap Z t i / gap W t i := ite_eq_left e

namespace Match
variable (h : Match W Z t)
include h

theorem along (hi : Far W i t) (hj : Far W j t) (e : Edge W i j) :
    weight W Z t i = weight W Z t j := by
  have a := h.old.standard.sym hi
  have b := h.old.standard.sym hj
  rw [far_weight hi.2,far_weight hj.2,h.new.line_eq rfl rfl rfl
      (h.no a.2) (h.no b.2) (h.edge e),h.old.silent.line_eq rfl rfl rfl a.2 b.2 e]

theorem transverse (hs : Half W) (ht : Positive W t)
    (hi : Far W i t) (e : Edge W j t) (g : Edge W i j) :
    gap Z i t = gap W i t ↔ weight W Z t i = weight W Z t j := by
  have hp := h.old.prime
  have a := h.old.standard.sym hi
  have hn := hs.on a ht
  have hz : gap Z t i = weight W Z t i * gap W t i := by
    rw [far_weight hi.2,div_mul_cancel₀ _ hn]
  have he : H Z t j = weight W Z t j * H W t j := by
    rw [near_weight e,h.amount_rev e]
  have z := h.new.angle_zero rfl rfl rfl (h.no a.2) (h.edge (hp.symm e)) (h.edge g)
  have w := h.old.silent.angle_zero rfl rfl rfl a.2 (hp.symm e) g
  rw [Rank2.Prime.angle,hz,he,h.H_fixed hi.1 (hp.ne e)] at z
  unfold Rank2.Prime.angle at w
  constructor
  · intro h'
    rw [h'] at z
    apply mul_right_cancel₀ (mul_ne_zero g hn)
    linear_combination z - weight W Z t j*w
  intro h'
  rw [h'] at z
  have hn'' : weight W Z t j ≠ 0 := by rw [near_weight e]; exact h.amount_ne e
  apply mul_left_cancel₀ (mul_ne_zero hn'' (show H W t j ≠ 0 from hp.symm e))
  linear_combination z - weight W Z t j*w

theorem positive_in (hs : Half W) (ht : Positive W t) (hi : Far W i t) :
    gap Z i t = gap W i t :=
  spread h.old.prime (weight W Z t) (fun i => gap Z i t = gap W i t)
    (fun _ _ => h.along) (fun _ _ => h.pinned) (fun _ _ => h.transverse hs ht) hi

theorem constant (hs : Half W) (ht : Positive W t) (hi : i ≠ t) (hj : j ≠ t) :
    weight W Z t i = weight W Z t j := by
  refine away_constant h.old.prime (fun k l hk hl e => ?_) hi hj
  by_cases g : H W k t = 0
  · by_cases f : H W l t = 0
    · exact h.along ⟨hk,g⟩ ⟨hl,f⟩ e
    exact (h.transverse hs ht ⟨hk,g⟩ f e).mp (h.positive_in hs ht ⟨hk,g⟩)
  by_cases f : H W l t = 0
  · exact ((h.transverse hs ht ⟨hl,f⟩ g (h.old.prime.symm e)).mp
      (h.positive_in hs ht ⟨hl,f⟩)).symm
  exact (e (Pulse.independent hs g f)).elim

theorem positive_scale (hs : Half W) (ht : Positive W t) : ∃ a, Scale W Z t a := by
  have hp := h.old.prime
  obtain ⟨j,e'⟩ := hp.has t
  have e := hp.symm e'
  refine ⟨weight W Z t j,by rw [near_weight e]; exact h.amount_ne e,?_,?_,?_⟩
  · intro i
    by_cases hi : H W i t = 0
    · rw [hi,h.no hi,mul_zero]
    rw [h.constant hs ht (hp.ne e) (hp.ne hi),near_weight hi,h.amount_eq hi]
  · intro i
    by_cases hi : Far W t i
    · rw [h.constant hs ht (hp.ne e) hi.1.symm,far_weight (h.old.standard.noEdge hi.2),
        div_mul_cancel₀ _ (hs.on hi ht)]
    obtain ⟨a,b⟩ := h.fixed_gap hi
    rw [a,b,mul_zero]
  intro i
  by_cases hi : Far W i t
  · exact h.positive_in hs ht hi
  obtain ⟨a,b⟩ := h.fixed_gap hi
  rw [a,b]

theorem scale : ∃ a, Scale W Z t a := by
  rcases h.old.kind with hf|hs
  · exact h.full_scale hf
  by_cases ht : Positive W t
  · exact h.positive_scale hs ht
  exact h.zero_scale hs ht

end Match
end Rank2.Internal.Exchange
