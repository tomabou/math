import NR15.Tier.SvChannels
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

theorem slot_lower (M : Endo) (i j : Dir I) :
    slot (lower M) i j = if i.2 = false ∧ j.2 = true then slot M i j else 0 := by
  obtain ⟨i,_|_⟩ := i <;> obtain ⟨j,_|_⟩ := j <;> simp [slot,lower,letter,coef]
  rw [show ((0,0):P) = 0 from rfl,map_zero]; rfl

theorem phase_step (s : I → ℤ) (i : Dir I) (a : I) (l : ℤ) :
    phase (switch a (stretch s a l)) i =
    phase (switch a s) i + if i.2 then -l else l := by
  obtain ⟨i,_|_⟩ := i <;> by_cases e : i = a <;> simp [phase,switch,stretch,e,Ne.symm] <;> omega

theorem Degree.stretch (h : Degree (switch a s) (switch a s) M d N) (u : 0 < l) :
    Degree (switch a (Wedge.stretch s a l)) (switch a (Wedge.stretch s a l)) M (d+2*l)
      (lower N) := by
  constructor
  · intro i j w
    have r := h.bound i j w
    rw [phase_step,phase_step]
    split <;> split <;> omega
  intro i j
  rw [slot_lower,h.tight,phase_step,phase_step]
  by_cases w : slot M i j = 0
  · simp [w]
  have r := h.bound i j w
  cases e : i.2 <;> cases f : j.2 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
    true_and,false_and,ite_false,ite_true] <;> split_ifs <;> first | rfl | omega

theorem switch_back (s : I → ℤ) (a : I) : switch a (switch a s) = s := by
  funext i; by_cases e : i = a <;> simp [switch,e]

theorem Degree.up (h : Degree s s M d N) (u : 0 < l)
    (q : Legal s w A) (z : Allowed s w a v) (e : v a = 1) :
    Degree (Wedge.stretch s a l) (Wedge.stretch s a l)
    (Radius.shift (lift_spin A a v e) M) (d+2*l)
    (tip a (Radius.shift ((bright_spin s A e).chain (flipped a)) N)) := by
  have k := (((h.conj (degree_lift q z e)).conj (degree_flip s a)).stretch u).conj
    (degree_flip (switch a (Wedge.stretch s a l)) a)
  rw [switch_back,shift_flip] at k
  rw [shift_chain (bright_spin s A e) (flipped a)]
  exact k

end NR15.Radius
