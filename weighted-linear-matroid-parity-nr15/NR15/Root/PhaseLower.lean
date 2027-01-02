import NR15.Root.PhaseExtra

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


theorem menu_min (N m q : ℕ) (ε : ℝ) :
    N * (q + m + 1) ≤ menu ε m q (2*((N-1)/2)+1) :=
  (Nat.mul_le_mul_right _ (show N ≤ 2*((N-1)/2)+1+1 by omega)).trans (by unfold menu; omega)

theorem first_min (N R G m q u : ℕ) (ε : ℝ) :
    N * (q + m + 1) ≤ Mileage.buildFee R G ((N-1)/2) m q u ε :=
  (menu_min _ _ _ _).trans (Nat.le_add_right _ _)

theorem last_min (N R G m q u : ℕ) (ε : ℝ) :
    N * (Mileage.temp R G q m u + 1) ≤ Mileage.buildFee R G ((N-1)/2) m q u ε := by
  rw [Mileage.temp]
  split
  next d =>
    rw [Mileage.buildFee,ite_eq_left d]
    exact (show N*(u+1) ≤ _ by simpa using menu_min N u 0 ε).trans (Nat.le_add_left _ _)
  exact first_min .. 

theorem table_min (N R G k : ℕ) (ε : ℝ) :
    (if replace R G k then N*R else 0) ≤
      2 * Mileage.resetFee R G ((N-1)/2) (R-1) (2*((N-1)/2)) k ε := by
  unfold Mileage.resetFee
  split
  next h =>
    rw [Nat.mul_comm N R]
    have u := Nat.mul_le_mul (show R ≤ R-1+1 by omega) (show N ≤ 2*(2*((N-1)/2)+1) by omega)
    rw [mul_left_comm] at u
    exact u.trans (by unfold Vault.toll; omega)
  exact Nat.zero_le _

variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.full_min (N R G : ℕ) (ε : ℝ) :
    let x := plea R G v P y₁
    N*(Port.width P.1.2 + (via v P.1.1 y₁).1 + 1) +
        N*(Port.width (outcome x).2.2.1.2+1) +
        (if (outcome x).2.1 then N*R else 0)
      ≤ 2*fullCharge N ε x := by
  intro x
  let m := (via v P.1.1 y₁).1
  let q := Port.width P.1.2
  let u := (via v P.2.1 y₁).1
  have z : (outcome x).2.1 = replace R G (Mileage.temp R G q m u) := by
    rw [← s₀.temp R G]
    rfl
  have t : Port.width (outcome x).2.2.1.2 ≤ Mileage.temp R G q m u := by
    rw [← s₀.temp R G]
    change Port.width (chosenTable (inputCheck x)) ≤ Port.width (selected x)
    rw [current_width]
    split <;> omega
  have c := (Nat.mul_le_mul_left N (Nat.add_le_add_right t 1)).trans (last_min _ _ _ _ _ _ ε)
  rw [z]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (le_max_right _ _))
  change N*(q+m+1)+_+_ ≤ 2*Mileage.costs R G ((N-1)/2) m q u (R-1) (2*((N-1)/2)) ε
  rw [Mileage.costs,Nat.mul_add 2]
  apply Nat.add_le_add
  · have := first_min N R G m q u ε; omega
  exact table_min ..

end NR15.Root.Board.Phase
