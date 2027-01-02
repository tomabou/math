import NR15.Flag.RTLast
import NR53.ReleaseAxes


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

variable {j : I} {v : I → F}

theorem fixed_top (h : v j = 1) (z : Wedge.Ext F (I → F)) :
    push (rebase j v) (focus j z) = focus j z := by
  rw [focus_def,map_add,map_smul,map_one,map_mul,basisElt,push_gen,push_gen,rebase_axis]
  have a : offset j v j = 0 := by simp [offset,h,axis]
  rw [a,zero_smul,add_zero]
  change _ + _ * gen F (_ + _ • axis F j) = _
  rw [map_add,map_smul,mul_add,mul_smul_comm,gen_self,smul_zero,add_zero]

theorem conserve (z : Exposure p s w b x y) (r : focus j y = y)
    (v₀ : v j = 1) (o : ∀ i, s i % 2 = 1) (h : b % 2 = 0)
    (f : Allowed p s j v) (u : 0 < l) (a : j ∈ L) (e : OnAxes L x)
    (d : ∀ i ∈ L, q i = stretch p j l i) :
    Exposure q s w b (push (rebase j v) x) y ∧
      OnAxes L (push (rebase j v) x) := by
  have v₁ : atPrice p j v j = 1 := by simp [atPrice,v₀]
  have g := fixed_top v₁ y
  rw [r] at g
  have c := z.rebase_at f (g:=atPrice p j v) (fun _ => rfl)
  rw [g] at c
  have t := c.stretch_part o h j u
  rw [r] at t
  have y₀ := e.shift a v
  exact ⟨reset_outside t y₀ (fun i z => (d i z).symm) (fun _ _ => rfl),y₀⟩


end NR15.Flag.RT
