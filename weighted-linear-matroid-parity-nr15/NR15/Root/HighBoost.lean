import NR15.Root.HighSignal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Halo
variable {I K J : Type} {a : Halo I K} {b : ℕ} {i j : I}
    {m : I → J} {intensity : I → ℕ}

def newTag (a : Halo I K) (m : I → J) (i : I) : K ⊕ J :=
  if 0 < a.level i then Sum.inl (a.site i) else Sum.inr (m i)

def boost (a : Halo I K) (m : I → J) (same : ∀ i j, m i = m j → a.d.val i j = 0)
    (intensity : I → ℕ) : Halo I (K ⊕ J) where
  d := a.d
  level := intensity
  site := a.newTag m
  common i j _ _ v := by
    by_cases e : 0 < a.level i <;> by_cases f : 0 < a.level j <;> simp [newTag,e,f] at v
    · exact a.common i j e f v
    · exact same i j v

variable (same : ∀ i j, m i = m j → a.d.val i j = 0)
include same

theorem boost_eq (y : m i = m j) (v : a.level i = a.level j)
    (r : 0 < a.level i → a.site i = a.site j) (e : intensity i = intensity j) :
    (a.boost m same intensity).color b i = (a.boost m same intensity).color b j := by
  have z : a.newTag m i = a.newTag m j := by
    unfold newTag
    by_cases h : 0 < a.level i
    · rw [← v,ite_eq_left h,ite_eq_left h,r h]
    rw [← v,ite_eq_right h,ite_eq_right h,y]
  have d : a.d.val i = a.d.val j := funext (Gap.congr (same _ _ y))
  simp only [color,rem,boost,e,d,z];rfl

theorem boost_toll (h : ∀ i, a.level i ≤ intensity i) (b : ℕ) :
    (a.boost m same intensity).toll b i j ≤ a.toll b i j +
      (intensity i - a.level i : ℕ) + (intensity j - a.level j : ℕ) := by
  have z : 0 < a.level i → 0 < a.level j → a.site i = a.site j →
      a.newTag m i = a.newTag m j := by
    intro u v e;simp [newTag,u,v,e]
  have x := h i
  have y := h j
  simp only [toll,rem,boost]
  by_cases u : a.newTag m i = a.newTag m j
  · erw [ite_eq_left u,abs_eq_max_neg,abs_eq_max_neg]
    split <;> omega
  erw [ite_eq_right u,abs_eq_max_neg]
  by_cases v : a.site i = a.site j
  · rw [ite_eq_left v]
    by_cases e : 0 < a.level i ∧ 0 < a.level j
    · exact absurd (z e.1 e.2 v) u
    omega
  rw [ite_eq_right v];omega

end Halo
end NR15.Root.High
