import NR15.Tier.QiSpace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}

theorem tight_allowed (e : Allowed p s j v) :
    Allowed p s j (atPrice p j v) := by
  intro i a
  exact e _ (fun h => a (by simp [atPrice,h]))

theorem tight_legal (e : Legal p s A) : Legal p s (exactForm p A) := by
  intro i j a
  rw [exactForm,matrix_at] at a
  exact e _ _ (fun h => a (by simp [tightMatrix,h]))

theorem focus_wipe (j : I) (x : Wedge.Ext F (I → F)) :
    wipe (focus j (wipe x)) = wipe (focus j x) := by
  conv_lhs => rw [wipe_eq x,map_sub,map_smul,focus_empty,map_sub,map_smul,wipe_one,
    smul_zero,sub_zero]

theorem peak_space (a : Space θ p d (wipe x)) (h : v j = 1)
    (g : Allowed p s j v) (e : Legal p s A) (r : ∀ i, s i % 2 = 1)
    (l₀ : 0 < l) (η : Option ℤ) :
    Space η (stretch p j l) (d - earn θ η (p j) l) (wipe (peak p A j v x)) := by
  have p₀ : atPrice p j v j = 1 := by simp [atPrice,h]
  have t : Space θ p (budget (0 : I → ℤ) [] (-d)) (wipe x) := by
    simpa [budget,excess,weight] using a
  have f := t.earn (tight_legal e) (tight_allowed g) r l₀ p₀ η
  let B := liftAt (exactForm p A) j (atPrice p j v) p₀
  have one : B 1 = 1 := by
    change Spin.single j (atPrice p j v) (exactForm p A) 1 = 1
    rw [Spin.single,(exactForm p A).one,map_one]
  have equal : wipe (B (wipe x)) = wipe (B x) := by
    conv_lhs => rw [wipe_eq x,map_sub,map_smul,one,map_sub,map_smul,wipe_one,
      smul_zero,sub_zero]
  change Space _ _ _ (wipe (B (wipe x))) at f
  rw [equal] at f
  have z := wipe_space (focus_space f j)
  rw [focus_wipe] at z
  have h₀ : budget (0 : I → ℤ) [] (-d + earn θ η (p j) l) =
      d - earn θ η (p j) l := by simp [budget,excess,weight];omega
  rw [h₀] at z
  exact z

def shift (β w : ℤ) (θ : Option ℤ) := θ.map (· + β*w)

theorem shift_lower (β w : ℤ) (θ : Option ℤ) (l : ℤ) :
    shift β w (lower θ l) = lower (shift β w θ) l := by
  cases θ <;> simp [shift,Height.lower] <;> omega

theorem shift_earn (β w : ℤ) (θ η : Option ℤ) (a l : ℤ) :
    earn (shift β w θ) (shift β w η) a l = earn θ η (a - β*w) l := by
  have p : meet (shift β w θ) a l = meet θ (a - β*w) l := by
    cases θ <;> simp [shift,meet]
    split_ifs <;> omega
  rw [earn,earn,p,Height.gap,Height.gap,←shift_lower]
  cases θ <;> cases η <;> simp [Height.lower,shift]

end NR15.Tier.Track
