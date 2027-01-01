import FastLDMI.Star.Reach

/-!
# Hyperplane and line descriptions

On a component with active hub the single equation is given by
the inverse transpose of the row of incoming signals. On every other
star we distinguish an inactive star from one reachable hub.
-/
open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System
noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

theorem pr_unit (h : S.Near i j) : S.pr i (unitVec F j) = unitVec F j := by
  ext k
  by_cases b : j = k
  · subst k; exact h.pr_eq _
  · simp only [pr,delta,if_neg b,ite_self]

namespace Blocks
variable (b : Blocks S)

def normal := b.Nᵀ *ᵥ S.y

theorem normal_dot (v : V → F) : b.normal ⬝ᵥ v = S.y ⬝ᵥ b.N *ᵥ v := by
  rw [normal,mulVec_transpose,dotProduct_mulVec]

theorem hyper (d : Parameters S) (hot : S.Hot i) (inc : S.pr i v = v) :
    S.Reach v ↔ b.normal ⬝ᵥ v = 0 := by
  rw [Reach.local_iff b d,normal_dot]
  refine ⟨Z.kills_y,fun z => Z.hot_of d hot ?_ z⟩
  rw [← b.N_pr,inc]

theorem nonzero (hot : S.Hot i) : S.pr i b.normal ≠ 0 := by
  intro zero
  let x := unitVec F (S.hub i)
  have inc := pr_unit (F := F) (S.near_hub i)
  have e : S.pr i b.normal ⬝ᵥ S.H *ᵥ x = 0 := by rw [zero,zero_dotProduct]
  rw [pr_dot,← H_pr,show S.pr i x = x from inc,normal_dot,NH] at e
  exact hot (by simpa [x] using e)


include b in
theorem hub_reached (d : Parameters S) (cold : ¬ S.Hot i) (signal : S.y i ≠ 0) :
    S.Reach (unitVec F (S.hub i)) := by
  have e : S.Z (unitVec F (S.hub i)) := by
    have g := (Z.first S i).smul (-(S.y i)⁻¹)
    rw [r,J_vec,show S.y (S.hub i) = 0 from not_ne_iff.mp cold,zero_smul,zero_sub,
      smul_neg,smul_smul,neg_mul,inv_mul_cancel₀ signal,neg_smul,one_smul,neg_neg] at g
    exact g
  have f : S.H *ᵥ unitVec F (S.hub i) = unitVec F (S.hub i) := by
    have k := pr_unit (F := F) (S.near_hub i)
    ext j
    by_cases l : S.Near i j
    · exact H_cold (mt (l.hot d).mpr cold) _
    · rw [← k,H_pr,pr_out l,pr_out l]
  rw [← f]; exact b.to_global d e

end Blocks

theorem Near.cold_eq (h : S.Near i j) (d : Parameters S) (cold : ¬ S.Hot i) :
    S.hub i = S.hub j := by
  induction h with
  | star e => exact e
  | link e => exact (cold (hot_bond d e)).elim
  | trans h _ ih ig => exact (ih cold).trans (ig (mt (h.hot d).mpr cold))

theorem Reach.cold_line (h : S.Reach v) (d : Parameters S) (cold : ¬ S.Hot i) :
    S.pr i v = v (S.hub i) • unitVec F (S.hub i) := by
  ext j
  by_cases e : S.hub i = j
  · subst j; rw [(near_hub _ _).pr_eq]; simp [unitVec]
  rw [Pi.smul_apply,delta,if_neg e,smul_zero]
  by_cases g : S.Near i j
  · rw [g.pr_eq]
    exact h.cold d (mt (g.hot d).mpr cold) (by rw [← g.cold_eq d cold]; exact Ne.symm e)
  · exact pr_out g _

end
end FastLDMI.Star.System
