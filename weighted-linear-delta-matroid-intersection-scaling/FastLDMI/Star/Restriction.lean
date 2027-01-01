import FastLDMI.Star.Projection

/-!
# Restriction to and from a component
-/
open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System
noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

def Uniform (S : System V F) (i : V) (x : V → F) :=
  ∃ a : F, S.pr i (S.P *ᵥ (x - S.pr i x)) = a • S.pr i S.y

namespace Uniform

theorem zero (S : System V F) (i : V) : S.Uniform i 0 :=
  ⟨0,by simp⟩

theorem add (h : S.Uniform i u) (g : S.Uniform i v) : S.Uniform i (u+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a+b,?_⟩
  rw [pr_add,add_sub_add_comm,mulVec_add,pr_add,ha,hb,add_smul]

theorem smul (h : S.Uniform i u) (t : F) : S.Uniform i (t • u) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨t*a,?_⟩
  rw [pr_smul,← smul_sub,mulVec_smul,pr_smul,ha,smul_smul]

theorem first (d : Parameters S) (hot : S.Hot i) (j : V) : S.Uniform i (S.r j) := by
  by_cases g : S.Near i j
  · exact ⟨0,by rw [pr_r,if_pos g,sub_self,mulVec_zero,pr_zero,zero_smul]⟩
  refine ⟨S.ratio (S.P *ᵥ S.r j) i,?_⟩
  rw [pr_r,if_neg g,sub_zero,← pr_smul]
  exact pr_congr (fun _ h => input_across d hot g h)

theorem second (d : Parameters S) (hot : S.Hot i) (j k : V) :
    S.Uniform i (S.mix j k) := by
  by_cases h : S.Near j k
  · by_cases g : S.Near i j
    · exact ⟨0,by rw [pr_mix h,if_pos g,sub_self,mulVec_zero,pr_zero,zero_smul]⟩
    obtain ⟨a,ha⟩ := mix_across d hot (mt (h.right i).mpr g) g
    refine ⟨a,?_⟩
    rw [pr_mix h,if_neg g,sub_zero,← pr_smul]
    exact pr_congr ha
  obtain ⟨a,b,e⟩ := outside_term d h
  rw [e]
  exact ((first d hot j).smul a).add ((first d hot k).smul b)

end Uniform

namespace Z
theorem across (h : S.Z v) (d : Parameters S) (hot : S.Hot i) (off : S.pr i v = 0) :
    ∃ t : F, S.pr i (S.P *ᵥ v) = t • S.pr i S.y := by
  have g := h.induction (P := S.Uniform i) (.zero _ _) (fun _ _ a b => a.add b)
    (fun t _ a => a.smul t) (Uniform.first d hot) (Uniform.second d hot)
  unfold Uniform at g
  rwa [off,sub_zero] at g

theorem passive (h : S.Z v) (d : Parameters S) (z : S.y i = 0) : (S.P *ᵥ v) i = 0 := by
  refine h.induction (P := fun x => (S.P *ᵥ x) i = 0) (by simp) ?_ ?_
    (vanish d z) (vanish_mix d z)
  · intro x y a b
    simp only [mulVec_add,Pi.add_apply] at *
    rw [a,b,add_zero]
  · intro t x a
    simp only [mulVec_smul,Pi.smul_apply] at *
    rw [a,smul_zero]


theorem hot_of (d : Parameters S) (hot : S.Hot i)
    (support : S.pr i v = v) (eq : S.y ⬝ᵥ v = 0) : S.Z v := by
  intro w hw
  have c : S.pr i w = S.pr i (S.ratio w i • S.y) := pr_congr (fun _ g => hw.local hot g d)
  rw [← support,← pr_dot,c,pr_dot,support,smul_dotProduct,eq,smul_zero]

/-- On a star with zero hub input, either only the hub is reachable,
or every coordinate is inactive. -/
theorem cold (h : S.Z v) (d : Parameters S) (z : S.y (S.hub i) = 0)
    (g : i ≠ S.hub i) : v i = 0 := by
  have vanish_r (j : V) : S.r j i = 0 := by
    rw [r,J_vec]
    simp only [Pi.sub_apply,Pi.smul_apply,delta,smul_eq_mul]
    have neq : S.hub j ≠ i := by
      rintro rfl
      exact g (S.fixed j).symm
    by_cases e : j = i
    · subst j; simp [z,Ne.symm g]
    · simp [neq,e]
  have vanish_m (j k : V) : S.mix j k i = 0 := by
    have f (j k : V) := congrFun (d.dr j k) i
    rw [mix,Pi.add_apply,← f,← f,Differential.vec_apply,Differential.vec_apply,
      vanish_r,vanish_r,map_zero,map_zero,zero_add]
  refine h.induction (P := fun x => x i = 0) rfl ?_ ?_ vanish_r vanish_m
  · intro x y a b; simp [a,b]
  · intro t x a; simp [a]

theorem frozen (h : S.Z v) (d : Parameters S)
    (z : ∀ j, S.hub j = i → S.y j = 0) (fixed : S.hub i = i) : v i = 0 := by
  have vanish_r (j : V) : S.r j i = 0 := by
    rw [r,J_vec]
    simp only [Pi.sub_apply,Pi.smul_apply,delta,smul_eq_mul]
    split_ifs <;> simp_all
  have vanish_m (j k : V) : S.mix j k i = 0 := by
    have f (j k : V) := congrFun (d.dr j k) i
    rw [mix,Pi.add_apply,← f,← f,Differential.vec_apply,Differential.vec_apply,
      vanish_r,vanish_r,map_zero,map_zero,zero_add]
  refine h.induction (P := fun x => x i = 0) rfl ?_ ?_ vanish_r vanish_m
  · intro x y a b; simp [a,b]
  · intro t x a; simp [a]

end Z
end
end FastLDMI.Star.System
