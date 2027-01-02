import NR15.Height.Space
import NR15.Height.Rise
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

theorem mod_two (s : I → ℤ) (o : ∀ i, s i % 2 = 1) (X : List I) (b : Even X.length) :
    weight s X % 2 = 0 := by
  have h : weight s X % 2 = (X.length:ℤ) % 2 := by
    clear b
    induction X with
    | nil => rfl
    | cons i X ih =>
      rw [weight_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have := o i
      omega
  rw [Nat.even_iff] at b
  omega

theorem of_polys (a : Polys (adjusted θ p) s w b x y)
    (o : ∀ i, s i % 2 = 1) (e : b % 2 = 0) (h : 0 < l) (j : I) :
    Space (lower θ l) (stretch p j l) (w - meet θ (p j) l) (wipe x) := by
  induction a with
  | zero => rw [map_zero]; exact .zero
  | add _ _ c d => rw [map_add]; exact c.add d
  | scale r _ c => rw [map_smul]; exact c.scale r
  | leaf X m a t =>
    have g := even_count o (X:=X) (by rwa [t])
    cases X with
    | nil => change Space _ _ _ (wipe (1:D)); rw [wipe_one]; exact .zero
    | cons i X =>
      rw [wipe_word]
      exact .term' _ m g (le_sub_iff_add_le.mpr ((raised θ p j h m g (by simp)).trans a))

theorem adjust_polys (a : Polys p s w b x y) (θ : Option ℤ) :
    ∃ z, Polys (adjusted θ p) s (5*w) b x z := by
  induction a with
  | zero => exact ⟨_,.zero⟩
  | add _ _ c d => exact ⟨_,c.choose_spec.add d.choose_spec⟩
  | scale r _ c => exact ⟨_,c.choose_spec.scale r⟩
  | leaf X m a t =>
    exact ⟨_,.leaf X m ((adjust_le θ p X).trans (by omega)) t⟩


end NR15.Height
