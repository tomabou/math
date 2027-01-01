import FastLDMI.Star.Components

/-!
# Restrictions from outside a component

At a missing link the first variations are locally proportional to the
input. Differentiating the missing-link identity at a neighboring arm
shows that the same factor works on the whole component.
-/

open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star.System
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k l : V} {u v : V → F}

theorem vanish (d : Parameters S) (z : S.y i = 0) (k : V) :
    (S.P *ᵥ S.r k) i = 0 := by
  rw [← d.dy, Differential.vec_apply,z,map_zero]

theorem separated (h : ¬ S.Near i j) : S.r i ⬝ᵥ S.P *ᵥ S.r j = 0 := by
  by_contra e
  exact h (.link e)

theorem direction_out (d : Parameters S) (apart : ¬ S.Near i j) :
    ∃ t : F, J F S.hub i *ᵥ S.P *ᵥ S.r j = t • S.r i := by
  by_cases h : S.Hot i
  · have e := separated apart
    rw [dotProduct_comm] at e
    exact ⟨_,direction h e⟩
  have z : S.y (S.hub i) = 0 := not_ne_iff.mp h
  by_cases w : S.y i = 0
  · exact ⟨0,by rw [J_vec,vanish d z,vanish d w]; simp⟩
  · refine ⟨(S.P *ᵥ S.r j) i / S.y i,?_⟩
    rw [J_vec,vanish d z,show S.r i = J F S.hub i *ᵥ S.y from rfl,J_vec,z,zero_smul,smul_sub,smul_zero,
      smul_smul,div_mul_cancel₀ _ w]

theorem dthird (d : Parameters S) (apart : ¬ S.Near i j) (away : ¬ S.Near k j)
    (hot : S.Hot k) :
    S.r i ⬝ᵥ (d.diff k).vec (S.P *ᵥ S.r j) =
      S.ratio (S.P *ᵥ S.r j) k * S.bond i k := by
  have ne : ¬ S.Near j k := fun a => away a.symm
  obtain ⟨t,ht⟩ := direction_out d ne
  have e := separated away
  rw [dotProduct_comm] at e
  rw [d.response,mix,direction hot e,ht,mulVec_add,mulVec_smul,mulVec_smul,
      dotProduct_add,dotProduct_smul,dotProduct_smul,separated apart,smul_zero,add_zero]
  rfl


theorem linked (d : Parameters S) (edge : S.bond i k ≠ 0) (apart : ¬ S.Near i j) :
    S.ratio (S.P *ᵥ S.r j) i = S.ratio (S.P *ᵥ S.r j) k := by
  have hot := hot_bond d edge
  have g : S.Near i k := .link edge
  have away : ¬S.Near k j := mt g.trans apart
  have z := congrArg (d.diff k).d (separated apart)
  have e := separated apart
  rw [dotProduct_comm] at e
  rw [Differential.dot,map_zero,dthird d apart away ((g.hot d).mp hot),d.dr,
    dotProduct_comm (_ *ᵥ S.P *ᵥ S.r k),action hot e,← bond] at z
  apply mul_right_cancel₀ edge
  linear_combination -z

theorem ratio_out (d : Parameters S) (g : S.Near i k) (apart : ¬ S.Near i j) :
    S.ratio (S.P *ᵥ S.r j) i = S.ratio (S.P *ᵥ S.r j) k := by
  induction g with
  | star h => simp [ratio,h]
  | link h => exact linked d h apart
  | trans h _ ih ig => exact (ih apart).trans (ig (mt h.trans apart))

theorem input_across (d : Parameters S) (hot : S.Hot i) (apart : ¬ S.Near i j)
    (g : S.Near i k) :
    (S.P *ᵥ S.r j) k = S.ratio (S.P *ᵥ S.r j) i * S.y k := by
  have v := separated (show ¬S.Near k j from mt g.trans apart)
  rw [dotProduct_comm] at v
  rw [ratio_out d g apart]
  exact proportion ((g.hot d).mp hot) v


theorem mix_across (d : Parameters S) (hot : S.Hot i) (apart : ¬ S.Near i j)
    (away : ¬ S.Near i l) :
    ∃ a : F, ∀ k, S.Near i k → (S.P *ᵥ S.mix l j) k = a * S.y k := by
  let q := S.ratio (S.P *ᵥ S.r j) i
  refine ⟨(d.diff l).d q + q * S.ratio (S.P *ᵥ S.r l) i,?_⟩
  intro k g
  have h := congrArg (d.diff l).d (input_across d hot apart g)
  have e := congrFun (d.response l j) k
  have f := congrFun (d.dy l) k
  rw [Differential.vec_apply] at e f
  rw [e,Differential.prod,f,input_across d hot away g] at h
  rw [h,add_mul,mul_assoc]

/-- Differentiating the zero input at a passive coordinate twice. -/
theorem vanish_mix (d : Parameters S) (z : S.y i = 0) (k l : V) :
    (S.P *ᵥ S.mix k l) i = 0 := by
  rw [← d.response, Differential.vec_apply,vanish d z,map_zero]

theorem outside_term (d : Parameters S) (apart : ¬ S.Near i j) :
    ∃ a b : F, S.mix i j = a • S.r i + b • S.r j := by
  obtain ⟨a,ha⟩ := direction_out d apart
  obtain ⟨b,hb⟩ := direction_out d (show ¬S.Near j i from fun e => apart e.symm)
  exact ⟨a,b,by rw [mix,ha,hb]⟩

end FastLDMI.Star.System
