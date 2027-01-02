import NR15.Height.Branch
import NR15.Height.Survive
import NR53.RouteKnown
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

/-- Only a change of a nontrivial cut may lose the four units
saved on the exposed pair. -/
def gap (θ η : Option ℤ) (l : ℤ) :=
  if θ = none ∨ lower θ l = η then (0:ℤ) else 4
def earn (θ η : Option ℤ) (a l : ℤ) := meet θ a l - gap θ η l

def score (start : ℕ → ℤ) (cut : ℕ → Option ℤ) :
    Structure I → ℕ → Option ℤ → ℤ
  | .void, _, _ | .pair .., _, _ => 0
  | .merge α β, o, θ => score start cut α o θ + score start cut β (o+α.nodes) θ
  | .stretchBy l α, o, θ =>
    let k := o+α.nodes
    score start cut α o (cut k) + earn (cut k) θ (start k) l

def excess (X : List I) : ℤ := 8*((X.length-1:ℕ):ℤ)
def budget (π : I → ℤ) (X : List I) (z : ℤ) := 5*weight π X + excess X - z

theorem fork (a : X ≠ []) (b : Y ≠ []) (π : I → ℤ) (w u : ℤ) :
    budget π X w + budget π Y u + 8 = budget π (X++Y) (w+u) := by
  have := List.length_pos_iff.mpr a
  have := List.length_pos_iff.mpr b
  unfold budget excess
  rw [List.length_append,BlockStep.append_cost]; omega

theorem Space.from_none (f : Space none p w x) (θ : Option ℤ) : Space θ p w x := by
  induction f with
  | zero => exact .zero
  | add _ _ d e => exact d.add e
  | scale r _ d => exact d.scale r
  | term' X n g b =>
    apply Space.term' X n g
    have z : weight (fun i => level none (p i)) X = 0 := by
      clear n g b
      induction X with
      | nil => rfl
      | cons i X ih =>
        rw [weight_cons,level,zero_add]
        exact ih
    unfold bill saving at b
    rw [z,ite_self,sub_zero] at b
    exact (sub_le_self _ (saving_bound ..).1).trans b

theorem Space.earn (f : Space θ p (budget π X w) x) (d : Legal p s A)
    (a : Allowed p s j v) (o : ∀ i, s i % 2 = 1) (h : 0 < l)
    (r : v j = 1) (η : Option ℤ) :
    Space η (stretch p j l) (budget π X (w + earn θ η (p j) l))
      (wipe (liftAt A j v r x)) := by
  have y := f.move d a o h r
  rw [Height.earn,gap]
  split
  · rename_i b
    rw [show budget π X (w + (meet θ (p j) l - 0)) =
      budget π X w - meet θ (p j) l by unfold budget; ring]
    rcases b with rfl|rfl
    · exact y.from_none η
    · exact y
  · exact (y.reduce η).grow (by unfold budget; omega)


end NR15.Height
