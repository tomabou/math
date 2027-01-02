import NR15.Tier.SvSkew
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

theorem slot_flip (a : I) (i j : Dir I) :
    slot (adj (flipped a) : Endo) i j =
    if i.1 = a then (if j = opposite i then 1 else 0) else -(if j = i then 1 else 0) := by
  rw [slot]
  split
  next u =>
    obtain ⟨i,_|_⟩ := i <;> change i = a at u <;> subst i <;>
      rw [← coef_letter,adj_flip] <;> simp [coef,opposite,exchangeAt,coord,axis]
  next u => rw [adj_flip_arm u,coef_letter]

theorem degree_flip (s : I → ℤ) (a : I) :
    Degree s (switch a s) (adj (flipped a) : Endo) 0 (adj (flipped a)) := by
  apply degree
  intro i j
  rw [slot_flip]
  by_cases h : i.1 = a
  · rw [ite_eq_left h]
    by_cases u : j = opposite i
    · rw [u,phase_opp]
      obtain ⟨i,_|_⟩ := i <;> change i = a at h <;> subst i <;> simp [phase,switch]
    simp [u]
  rw [ite_eq_right h]
  by_cases u : j = i
  · simp [u,phase,switch,h]
  simp [u]

theorem adj_trans (g : Spin B) (u : Spin E) :
    adj (g.chain u) = (adj u).comp (adj g) := LinearMap.ext (adj_join g u)

theorem degree_lift (q : Legal s w A) (z : Allowed s w a v) (e : v a = 1) :
    Degree s s (adj (lift_spin A a v e)) 0 (adj (bright_spin s A e)) := by
  change Degree s s (adj ((paired A).chain (changed (shear _ _ e)))) 0
    (adj ((paired (exactForm s A)).chain (changed (shear a (atPrice s a v) (by simp [atPrice,e])))))
  rw [adj_trans,adj_trans]
  exact (degree_pair q).chain (degree_shear z e _)

theorem shift_chain (g : Spin B) (u : Spin E) (M : Endo) :
    shift (g.chain u) M = shift u (shift g M) := by
  apply LinearMap.ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj (g.chain u)) p
  rw [shift_adj,adj_join g u,adj_join g u,shift_adj,shift_adj]

theorem shift_flip (a : I) (M : Endo) :
    shift (flipped a) (shift (flipped a) M) = M := by
  apply LinearMap.ext
  intro p
  conv => lhs;arg 2; rw [← adj_flip_twice a p]
  rw [shift_adj,shift_adj,adj_flip_twice]

end NR15.Radius
