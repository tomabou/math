import NR15.Lith.Clip
import NR53.OpenProof
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}

variable {x' : Ext F (I → F)}
theorem Clip.add (u : Clip p s j w b x y) (v : Clip p s j w b x' y') :
    Clip p s j w b (x+x') (y+y') := by
  refine ⟨by rw [map_add,u.top,v.top],?_,?_⟩
  · rw [map_add,u.nil,v.nil,map_add]
    split <;> simp
  intro i
  rw [map_add,Pi.add_apply,u.pair,v.pair,map_add,Pi.add_apply]
  split <;> simp

theorem Clip.smul (u : Clip p s j w b x y) (k : F) :
    Clip p s j w b (k • x) (k • y) := by
  refine ⟨by rw [map_smul,u.top],?_,?_⟩
  · rw [map_smul,u.nil,map_smul]
    split <;> simp
  intro i
  rw [map_smul,Pi.smul_apply,u.pair,map_smul,Pi.smul_apply]
  split <;> simp

theorem Clip.zero : Clip p s j w b (0:D) 0 := by
  refine ⟨map_zero _,?_,fun i => ?_⟩ <;> simp

def Synth (P : FamilyOut F I) (w b : ℤ) (x y : D) : Prop :=
  (x,y) ∈ Submodule.span F {r : D × D | P w b r.1 r.2}

theorem tight (r : Realizes p s P (stars F j L)) (e : Exposure p s w b x y)
    (k : y ∈ Submodule.span F (stars F j L)) :
    ∃ a, Synth P w b a y := by
  have o := clip_self e (focus_span j L k)
  rw [← r.span] at k
  suffices ∃ a z, Synth P w b a z ∧ Clip p s j w b y z by
    obtain ⟨a,z,m,t⟩ := this
    exact ⟨a,o.only t ▸ m⟩
  clear e o
  induction k using Submodule.span_induction with
  | mem y m =>
    obtain ⟨w',b',z,g⟩ := m
    by_cases h : w' = w ∧ b' = b
    · obtain ⟨rfl,rfl⟩ := h
      refine ⟨z,y,Submodule.subset_span g,clip_self (r.bound g).1 (focus_span j L ?_)⟩
      rw [← r.span]
      exact Submodule.subset_span ⟨_,_,_,g⟩
    exact ⟨0,0,Submodule.zero_mem _,clip_off (r.bound g).1 h j⟩
  | zero => exact ⟨0,0,Submodule.zero_mem _,Clip.zero⟩
  | add _ _ _ _ t u =>
    obtain ⟨z,v,h,a⟩ := t
    obtain ⟨z',v',h',a'⟩ := u
    exact ⟨_,_,Submodule.add_mem _ h h',a.add a'⟩
  | smul k _ _ t =>
    obtain ⟨z,v,h,a⟩ := t
    exact ⟨_,_,Submodule.smul_mem _ k h,a.smul k⟩


end NR15.Lith
