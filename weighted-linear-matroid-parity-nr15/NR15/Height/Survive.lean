import NR15.Height.Strict
import NR15.Height.Safe
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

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

theorem Exact.combine (a : Exact α B ρ X x) (b : Exact β E ρ Y y)
    (u : Confined B α.zone) (v : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (m : Pick α X) (n : Pick β Y) :
    Exact (.merge α β) (B.trans E) ρ (X++Y) (x*y) := by
  intro f h
  have left (z : D) (w : ∀ T, Below α ρ X T → f (raw B T * z) = 0) :
      f (x*z) = f (raw B X*z) :=
    a (f.comp (LinearMap.mulRight F z)) w
  have right (R : List I) (e : Below β ρ Y R) : f (x * raw E R) = 0 := by
    refine (left _ ?_).trans ?_
    · intro T t
      rw [← join u v d t.pick e.pick]
      exact h _ (t.both e)
    · rw [← join u v d m e.pick]
      exact h _ (e.right m)
  rw [join u v d m n]
  refine (b (f.comp (LinearMap.mulLeft F x)) right).trans ?_
  apply left
  intro T t
  rw [← join u v d t.pick n]
  exact h _ (t.left n)

theorem Exact.raise (a : Exact α B ρ X x) (m : Pick α X) (e : X ≠ [])
    (s : Safe (.stretchBy l α) (B.trans E) H ρ)
    (d : Blank (.stretchBy l α) H) (u : Confined (B.trans E) α.zone) :
    Exact (.stretchBy l α) (B.trans E) ρ X (wipe (E x)) := by
  intro f h
  have w : f (E x) = f (raw (B.trans E) X) :=
    a (f.comp E.toLinearMap) (fun Y b => h Y (b.up l))
  rw [wipe_eq,map_sub,w]
  by_cases k : 0 ≤ weight ρ X
  · have z := h [] (below_empty e k _)
    rw [raw_nil u] at z
    rw [map_smul,z,smul_zero,sub_zero]
  · have z : vac (E x) = 0 :=
      (a (vac.toLinearMap.comp E.toLinearMap)
        (fun _ b => s.local_read d u b.pick (lt_of_le_of_lt b.cheap (lt_of_not_ge k)))).trans
        (s.local_read d u m (lt_of_not_ge k))
    rw [z,zero_smul,map_zero,sub_zero]


end NR15.Height
