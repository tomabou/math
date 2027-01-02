import NR15.Tier.SvComp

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


def opposite (i : Dir I) : Dir I := (i.1,!i.2)

@[simp] theorem opposite_twice (i : Dir I) : opposite (opposite i) = i :=
  by simp [opposite]

theorem phase_opp (s : I → ℤ) (i : Dir I) : phase s (opposite i) = -phase s i := by
  cases i with
  | mk i b => cases b <;> simp [phase,opposite]

theorem cPair_symm (p q : P) : cPair p q = cPair q p := add_comm _ _

theorem mirror (g : Spin B) (i j : Dir I) :
    slot (adj g.reverse) i j = slot (adj g) (opposite j) (opposite i) := by
  have h := cPair_adj g (adj g.reverse (letter F j)) (letter F (opposite i))
  rw [adj_back',cPair_symm,pair_coef,pair_coef] at h
  simpa only [slot,opposite,Bool.not_not] using h.symm

theorem Bound.reverse {g : Spin B} (h : Bound s t (adj g) d) :
    Bound t s (adj g.reverse) d := by
  intro i j a
  rw [mirror g] at a
  have r := h _ _ a
  rw [phase_opp,phase_opp] at r
  omega

theorem Degree.reverse {g : Spin B} {u : Spin E} (h : Degree s t (adj g) d (adj u)) :
    Degree t s (adj g.reverse) d (adj u.reverse) := by
  refine ⟨h.bound.reverse,?_⟩
  intro i j
  rw [mirror u,mirror g,h.tight,phase_opp,phase_opp]
  exact if_congr (by omega) rfl rfl

theorem Degree.conj (h : Degree s s M d N) {g : Spin B} {u : Spin E}
    (a : Degree s t (adj g) 0 (adj u)) :
    Degree t t (Radius.shift g M) d (Radius.shift u N) :=
  h.shift g u a a.reverse

end NR15.Radius
