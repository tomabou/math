import NR53.SwapPort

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

/-- Height of a point relative to a cut. A closed interval is split at
the cut itself so that an endpoint hit also raises the height. -/
def level : Option ℤ → ℤ → ℤ
  | none, _ => 0
  | some c, a => if a < c then 0 else if a = c then 1 else 2

def lower (θ : Option ℤ) (l : ℤ) := θ.map (· - l)

def meet : Option ℤ → ℤ → ℤ → ℤ
  | none, _, _ => 0
  | some c, a, l => if a ≤ c ∧ c ≤ a+2*l then 1 else 0

def adjusted (θ : Option ℤ) (p : I → ℤ) (i : I) := 5*p i - level θ (p i)

def saving (θ : Option ℤ) (p : I → ℤ) (X : List I) : ℤ :=
  if X.length = 2 then weight (fun i => level θ (p i)) X else 0
def bill (θ : Option ℤ) (p : I → ℤ) (X : List I) := 5 * weight p X - saving θ p X

theorem level_bound (θ : Option ℤ) (a : ℤ) : 0 ≤ level θ a ∧ level θ a ≤ 2 := by
  cases θ <;> simp only [level] <;> omega

theorem meet_bound (θ : Option ℤ) (a l : ℤ) : 0 ≤ meet θ a l ∧ meet θ a l ≤ 1 := by
  cases θ <;> simp only [meet] <;> omega

theorem gain (θ : Option ℤ) (a : ℤ) (h : 0 < l) :
    level θ a + meet θ a l ≤ level (lower θ l) (a+l) := by
  cases θ <;> simp only [lower,Option.map,meet,level] <;> omega

theorem same (θ : Option ℤ) (a l : ℤ) :
    level (lower θ l) (a-l) = level θ a := by
  cases θ <;> simp only [lower,Option.map,level]; omega

theorem mono (θ : Option ℤ) (v : a ≤ b) : 5*a - level θ a ≤ 5*b - level θ b := by
  rcases v.eq_or_lt with e|e
  · rw [e]
  have := level_bound θ a
  have := level_bound θ b
  omega

theorem levels (θ : Option ℤ) (p : I → ℤ) (X : List I) :
    0 ≤ weight (fun i => level θ (p i)) X ∧
      weight (fun i => level θ (p i)) X ≤ 2 * (X.length:ℤ) := by
  induction X with
  | nil => simp
  | cons i X ih =>
    rw [weight_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have := level_bound θ (p i)
    omega

theorem saving_bound (θ : Option ℤ) (p : I → ℤ) (X : List I) :
    0 ≤ saving θ p X ∧ saving θ p X ≤ 4 := by
  have := levels θ p X
  unfold saving
  split <;> omega

theorem adjust_sum (θ : Option ℤ) (p : I → ℤ) (X : List I) :
    weight (adjusted θ p) X = 5 * weight p X - weight (fun i => level θ (p i)) X := by
  induction X with
  | nil => simp
  | cons i X ih =>
    rw [weight_cons,weight_cons,weight_cons,ih,adjusted]; ring

theorem adjust_le (θ : Option ℤ) (p : I → ℤ) (X : List I) :
    weight (adjusted θ p) X ≤ 5 * weight p X := by
  rw [adjust_sum]
  exact sub_le_self _ (levels ..).1


end NR15.Height
