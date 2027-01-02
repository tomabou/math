import NR15.Root.PhaseCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}

def increment (R G : ℕ) (H : Finset J) (a b : ∀ i,Y i) :=
  Mileage.count R G ((changes a b).card*2 + 2) (thin H a b)

def holdCost (R G : ℕ) (P : Pair F) (z : ℕ) :=
  64* (Mileage.use R G (Mileage.credit R G (Port.width P.1.2) z))

def quota (R G Z K : ℕ) := 256*(Mileage.load R G K + Mileage.use R G Z)

theorem hold_nonneg (R G : ℕ) (P : Pair F) (z : ℕ) : 0 ≤ holdCost R G P z :=
  mul_nonneg (by norm_num) (Mileage.use_nonneg ..)

def invoice (N R G K Z l : ℕ) (ε : ℝ) :=
  256*Mileage.unit N R ε * (l*Mileage.load R G K + Mileage.use R G Z)

def PaidUp (N R G : ℕ) (ε : ℝ) (z H : ℕ) (P : Pair F) (a : ℕ) (K : ℕ) :=
  (G:ℝ)*a + Mileage.unit N R ε*holdCost R G P H ≤ invoice N R G K z P.1.1.1 ε

theorem paid_blank : PaidUp N R G ε 0 0 (opening v) 0 K₀ := by
  have z : Port.width (opening v).1.2 = 0 := rfl
  have h : (opening v).1.1.1 = 0 := rfl
  simp [PaidUp,holdCost,z,h,invoice,Mileage.credit,Mileage.count]

theorem PaidUp.bound {a z r : ℕ} (x : PaidUp N R G ε z r P a K₀)
    (g : 0 < G) (v : P.1.1.1 ≤ G) :
    (a:ℝ) ≤ 256*Mileage.unit N R ε*(Mileage.load R G K₀ + Real.sqrt R*z) := by
  have b := le_trans (le_add_of_nonneg_right
    (mul_nonneg (Mileage.unit_nonneg ..) (hold_nonneg ..))) x
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) (Mileage.load_nonneg R G K₀)
  have c := mul_le_mul_of_nonneg_left h (Mileage.unit_nonneg N R ε)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < G by positivity)
  unfold invoice Mileage.use at b
  linarith only [b,c]

variable {z r : ℕ}
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.carry (e : Scale N R G ε) (o₀ : 2*total v+1 ≤ N)
    (lim : Limit R G v) (u : Sound M W U U₀ o a c rank γ id v R G P)
    (x : tight R G v P) (cap : y₁.1 ≤ G)
    (k : G^8 < R → (changes o b).card*2 + y₁.1*2 ≤ K₀)
    (y : R ≤ G^8 → G^5 < R → rankBase R H)
    (p : PaidUp N R G ε z (thin H c a) P r K₀) :
    let x₀ := plea R G v P y₁
    PaidUp N R G ε (z+increment R G H a b)
      (if resetHere (inputCheck x₀) then 0 else thin H c b)
      (outcome x₀).2.2 (r+charge ε x₀) K₀ := by
  have h := Mileage.total_bound (s₀.meter e o₀ lim u) (s₀.quota lim u x cap k y) e
    (s₀.debit R G H)
  rw [← s₀.fee_eq R G ε,s₀.size_now] at h
  intro x₀
  have q : (outcome x₀).2.2.1.1.1 = P.1.1.1+1 := s₀.one
  unfold PaidUp holdCost invoice at p ⊢
  rw [q,Mileage.use_add]
  unfold increment x₀
  push_cast
  linarith only [h,p]

end NR15.Root.Board.Phase
