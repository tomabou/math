import NR15.WP.Route

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}

abbrev Caps := Bool → Finset ℕ

def volume (U : Caps) (fee : Bool → ℕ) :=
  (U false).card * fee false + (U true).card * fee true

def classify (U : Caps) (s : ℕ → ℕ) : Caps := fun b => (U b).image s

def assets (conf : Source.Params) (p : Atlas R V A) (U : Caps) :=
  volume (classify U p.key) (delayFee conf)

variable {U₀ : Caps}
theorem classify_top (U : Caps) (s : ℕ → ℕ) (b : Bool) :
    (classify U s b).card ≤ (U b).card := card_image_le

theorem volume_le {U T : Caps} {fee : Bool → ℕ}
    (h : ∀ b, (U b).card ≤ (T b).card) : volume U fee ≤ volume T fee :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (h false)) (Nat.mul_le_mul_right _ (h true))

theorem assets_le (conf : Source.Params) (p : Atlas R V A) (U : Caps) :
    assets conf p U ≤ volume U (delayFee conf) :=
  volume_le (classify_top _ _)

theorem classify_lt (v : p.Next q) (x : i ∈ D) (y : j ∈ D)
    (u : p.key i ≠ p.key j) (e : q.key i = q.key j) :
    (D.image q.key).card < (D.image p.key).card := by
  classical
  let m (k : ℕ) := if h : k ∈ D.image p.key then q.key (mem_image.mp h).choose else 0
  have a (k : ℕ) (w : k ∈ D) : m (p.key k) = q.key k := by
    dsimp [m]
    rw [dite_eq_left (mem_image_of_mem _ w)]
    exact v.link (mem_image.mp (mem_image_of_mem p.key w)).choose_spec.2
  rw [show D.image q.key = (D.image p.key).image m by
    rw [image_image];exact image_congr fun k w => (a _ w).symm]
  exact lt_of_le_of_ne card_image_le fun l => u (card_image_iff.mp l
    (mem_image_of_mem _ x) (mem_image_of_mem _ y) (by rw [a i x,a j y,e]))

theorem classify_mono (v : p.Next q) (D : Finset ℕ) :
    (D.image q.key).card ≤ (D.image p.key).card := by
  classical
  let m (k : ℕ) := if h : k ∈ D.image p.key then q.key (mem_image.mp h).choose else 0
  have a (k : ℕ) (w : k ∈ D) : m (p.key k) = q.key k := by
    dsimp [m]
    rw [dite_eq_left (mem_image_of_mem _ w)]
    exact v.link (mem_image.mp (mem_image_of_mem p.key w)).choose_spec.2
  rw [show D.image q.key = (D.image p.key).image m by
    rw [image_image];exact image_congr fun k w => (a _ w).symm]
  exact card_image_le

theorem assets_mono (v : p.Next q) (conf : Source.Params) (U : Caps) :
    assets conf q U ≤ assets conf p U := volume_le fun _ => classify_mono v _

theorem assets_pay (v : p.Next q) (x : i ∈ U₀ β) (y : j ∈ U₀ β)
    (u : p.key i ≠ p.key j) (e : q.key i = q.key j) (conf : Source.Params) :
    assets conf q U₀ + delayFee conf β ≤ assets conf p U₀ := by
  have w := Nat.mul_le_mul_right (delayFee conf β) (classify_lt v x y u e)
  rw [Nat.succ_mul] at w
  have z := Nat.mul_le_mul_right (delayFee conf (!β)) (classify_mono v (U₀ (!β)))
  simp only [assets,volume,classify]
  cases β <;> simp only [Bool.not_false,Bool.not_true] at z w ⊢ <;> omega

end NR15.WP
