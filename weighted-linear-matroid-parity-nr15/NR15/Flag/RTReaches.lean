import NR15.Flag.RTEarn
import NR53.MaskWedge

/-! Strictly lower terms remain strictly lower when sent through a
price nonincreasing map. This also applies to a change of ambient axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {S : Finset ℤ} {i j k : I} {v : I → F} {h : v j = 1}

theorem wipe_leading (e : Exposure p s w b x y) :
    Exposure p 0 w 0 (wipe x) (wipe y) := by
  rw [wipe_eq,wipe_eq]
  apply e.forget_side.sub
  rw [e.scalar.2]
  by_cases a : w = 0
  · subst w
    rw [ite_eq_left rfl]
    exact .scale _ .nil
  rw [ite_eq_right a,zero_smul]
  by_cases t : vac x = 0
  · rw [t,zero_smul]; exact .zero
  have h := (e.scalar.1 t).1
  exact (Exposure.nil.scale _).up (by omega)

/-- The response contains a nonscalar term of the indicated price or higher. -/
def Reaches (p : I → ℤ) (w : ℤ) (x : D) :=
  ¬ Exposure p 0 w 0 (wipe x) 0

theorem exposed (e : Exposure p s w b x y) (v : wipe y ≠ 0) :
    Reaches p w x := fun k => v (Spin.identical (wipe_leading e) k)

theorem Reaches.scalar {f : F} (e : Reaches p w (f • x)) : Reaches p w x := by
  intro t
  apply e
  rw [map_smul]
  simpa only [smul_zero] using t.scale f

theorem Reaches.contact (e : Reaches p w (H.C x)) (t : Wedge.Legal p s H) :
    Reaches p w x := by
  intro b
  have l : Wedge.Legal p 0 H := fun i j f => ⟨(t i j f).1,by simp⟩
  have a := wipe_leading (b.contract l.zero_slack)
  rw [map_zero,map_zero] at a
  have y : wipe (H.C (wipe x)) = wipe (H.C x) := by
    conv_lhs => rw [wipe_eq x,map_sub,map_smul,H.one,map_sub,map_smul,wipe_one,smul_zero,sub_zero]
  rw [y] at a
  exact e a

variable {J : Type} [DecidableEq J] [Fintype J]
variable {u : J → ℤ} {f : (I → F) →ₗ[F] (J → F)}
def trimAt (f : (I → F) →ₗ[F] (J → F)) (p : I → ℤ) (q : J → ℤ) :=
  Wedge.extend (F:=F) (fun i => ∑ j, if q j = p i then f (axis F i) j • axis F j else 0)

theorem trimAt_ok (a : ∀ i j, f (axis F i) j ≠ 0 → u j ≤ p i) (i : I) :
    Exposure u 0 (p i) 0 (gen F (f (axis F i)))
      (gen F (trimAt f p u (axis F i))) := by
  have z : f (axis F i) = ∑ j, f (axis F i) j • axis F j := by
    ext j
    exact (embed_at (f:=id) Function.injective_id (f (axis F i)) j).symm
  rw [trimAt,extend_axis]
  conv => arg 5; rw [z,map_sum]
  rw [map_sum]
  refine Exposure.sum _ _ _ (fun j _ => ?_)
  split
  · rename_i h
    rw [map_smul]
    exact ((Exposure.atom u 0 j).scale _).change h rfl
  rename_i h
  rw [map_zero,map_smul]
  by_cases g : f (axis F i) j = 0
  · rw [g,zero_smul]; exact .zero
  exact ((Exposure.atom u 0 j).scale _).up (lt_of_le_of_ne (a _ _ g) h)

theorem Reaches.through (e : Reaches u w (push f x))
    (a : ∀ i j, f (axis F i) j ≠ 0 → u j ≤ p i) :
    Reaches p w x := by
  intro h
  have b := wipe_leading (h.transport (r:=0) (f:=f) (g:=trimAt f p u) (trimAt_ok a))
  rw [map_zero,map_zero] at b
  have y : wipe (push f (wipe x)) = wipe (push f x) := by
    conv_lhs => rw [wipe_eq x,map_sub,map_smul,map_one,map_sub,map_smul,wipe_one,smul_zero,sub_zero]
  rw [y] at b
  exact e b

end NR15.Flag.RT
