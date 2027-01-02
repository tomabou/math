import NR15.Flag.CapeCount
/-! Unit charge for a path. It only depends on the two bands and
therefore agrees across a retained prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def load (N R : ℕ) (p : Level.Sound n x) (q : Slot x) :=
  N*2^shade p q + 2*R*2^lev p q

theorem under.load_eq (u : under p q r) : load N R p q = load N R p r := by
  obtain ⟨e,d⟩ := same_rank u.2.2 u.2.1
  rw [load,load,e,d]

theorem dark_low (p : Level.Sound n x) (q : Slot x) :
    2^shade p q ≤ dark p q := Nat.pow_log_le_self 2 (positive p q).ne'

theorem dark_high (p : Level.Sound n x) (q : Slot x) :
    dark p q < 2^shade p q*2 := by
  rw [← pow_succ]
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem low_charge (N R : ℕ) (p : Level.Sound n x) (q : Slot x) :
    load N R p q ≤ scaled N R x (point p q) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (dark_low p q)) (Nat.mul_le_mul_left _ (lev_pos p q))

theorem high_charge (N R : ℕ) (p : Level.Sound n x) (q : Slot x) :
    scaled N R x (point p q) ≤ load N R p q * 2 := by
  rw [load,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc (2*R)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (dark_high p q).le)
    (Nat.mul_le_mul_left _ (lev_more p q).le)

include g₀ a p₀ p₁

theorem Lift.load_eq (v : Lift p₀ p₁ u σ q z) :
    load N R p₀ q = load N R p₁ z := by
  rw [load,load,shade,shade,lev,lev,v.rows p₀ p₁ g₀ a,v.width p₀ p₁ g₀ a]

theorem same_load (v : paired p₀ p₁ u σ q z) :
    load N R p₀ q = load N R p₁ z :=
  (current (Nat.zero_le _)).1.load_eq.trans
    ((Lift.load_eq p₀ p₁ g₀ a v).trans (current (Nat.zero_le _)).1.load_eq.symm)

end NR15.Flag.Aux.Ridge

