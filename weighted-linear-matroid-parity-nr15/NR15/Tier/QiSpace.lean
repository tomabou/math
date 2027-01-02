import NR15.Height.Total
import NR15.Tier.PbRiver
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

theorem tight (a : Exposure p s w b x y) : Exposure p 0 w 0 y y := by
  induction a with
  | nil => exact .nil
  | zero | up => exact .zero
  | add _ _ a b => exact .add a b
  | scale d _ a => exact a.scale d
  | left i _ a => simpa only [Pi.zero_apply,zero_add] using a.left i

theorem visible (a : Exposure p s w b x y) :
    Exposure p 0 w 0 (wipe y) (wipe y) := by
  rw [wipe_eq]
  by_cases e : w = 0
  · subst w;exact (tight a).sub (Exposure.nil.scale (vac y))
  rw [a.scalar.2,ite_eq_right e,zero_smul,sub_zero]
  exact tight a

theorem suppressed (a : Space θ p d x) (h : d < 5*w-4) :
    Exposure p 0 w 0 x 0 := by
  induction a with
  | zero => exact .zero
  | add _ _ a b => simpa only [add_zero] using a.add b
  | scale c _ a => simpa only [smul_zero] using a.scale c
  | term' X n e y =>
    have m := saving_bound θ p X
    unfold Height.bill at y
    have k : weight p X < w := by omega
    have z : weight (0 : I → ℤ) X = 0 := by
      clear m y k n e
      induction X with
      | nil => rfl
      | cons i X ih => change (0:ℤ) + weight (0 : I → ℤ) X = 0;rw [ih,add_zero]
    exact ((Exposure.of_term (F:=F) p (0 : I → ℤ) X).up k).change rfl z

theorem saved (a : Space θ p d (wipe y)) (h : Exposure p s w b x y)
    (v : wipe y ≠ 0) : 5*w-4 ≤ d := by
  by_contra! f
  exact v (Spin.identical (visible h) (suppressed a f))

theorem full_space (a : Space θ p d (wipe y)) (h : Exposure p s w b x y)
    (v : wipe y ≠ 0) : Space θ p (d+4) y := by
  have z : Space θ p (d+4) (vac y • (1 : Wedge.Ext F (I → F))) := by
    by_cases e : w = 0
    · have u := saved a h v
      exact .scale _ (.term' [] List.nodup_nil (⟨0,rfl⟩)
        (by simp [Height.bill,saving,weight];omega))
    rw [h.scalar.2,ite_eq_right e,zero_smul]
    exact .zero
  simpa only [wipe_eq,sub_add_cancel] using (a.grow (by omega : d ≤ d+4)).add z

theorem focus_space (a : Space θ p d x) (j : I) : Space θ p d (focus j x) := by
  induction a with
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact a.add b
  | scale c _ a => rw [map_smul];exact .scale c a
  | term' X q e y =>
    have u := Space.term' (F:=F) X q e y
    rcases X with _|⟨i,_|⟨k,_|⟨r,l⟩⟩⟩
    · change Space _ _ _ (focus j 1)
      rw [focus_empty]
      exact u
    · simp at e
    · rw [focus_pair]
      split
      · exact u
      exact .zero
    rw [focus_long]
    exact .zero

theorem wipe_space (a : Space θ p d x) : Space θ p d (wipe x) := by
  induction a with
  | zero => rw [map_zero];exact .zero
  | add _ _ a b => rw [map_add];exact a.add b
  | scale c _ a => rw [map_smul];exact .scale c a
  | term' X q e y =>
    cases X with
    | nil => change Space _ _ _ (wipe 1);rw [wipe_one];exact .zero
    | cons i X => rw [wipe_word];exact .term' _ q e y

end NR15.Tier.Track
