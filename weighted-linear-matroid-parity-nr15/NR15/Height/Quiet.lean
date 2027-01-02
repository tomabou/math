import NR15.Height.Region
import NR53.TraceWalk
import NR53.SwapWords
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

theorem vanishes (z : OnAxes L x) (d : Dual F (I → F))
    (u : ∀ i ∈ L, d (axis F i) = 0) : cut d x = 0 := by
  induction z with
  | unit => exact cut_one _
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | scale c _ a => rw [map_smul,a,smul_zero]
  | left h _ f => rw [basisElt,cut_gen,u _ h,zero_smul,f,mul_zero,sub_zero]

theorem quiet (z : OnAxes L x) (b : ∀ i ∈ L, ∀ j ∈ L, H.val (axis F i) (axis F j) = 0) :
    H.C x = x := by
  induction z with
  | unit => exact H.one
  | zero => exact map_zero _
  | add _ _ a c => rw [map_add,a,c]
  | scale r _ a => rw [map_smul,a]
  | left h a f =>
    rw [basisElt,H.expand,f,vanishes a _ (b _ h),add_zero]

theorem no_pick (α : Structure I) : Pick α [] := by
  induction α with
  | void => exact .void
  | pair => exact .empty
  | merge _ _ a b => exact Pick.both a b
  | stretchBy _ _ a => exact .high a

def raw (B : Op) (X : List I) := B (term F X.reverse)

theorem raw_nil (u : Confined B L) : raw B [] = 1 := u.one

theorem raw_on (u : Confined B α.zone) (v : Pick α X) :
    OnAxes α.zone (raw B X) :=
  u.inside (Set.Subset.refl _) (term_in (fun i h => v.belongs i (List.mem_reverse.mp h)))

def Safe (α : Structure I) (B : Op) (H : Form F (I → F)) (ρ : I → ℤ) :=
  ∀ X, Pick α X → weight ρ X < 0 → vac (H.C (raw B X)) = 0


end NR15.Height
