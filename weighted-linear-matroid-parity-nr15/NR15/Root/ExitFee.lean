import NR15.Root.ExitJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Exit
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
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}



variable {z₀ : Last.Answer} {d : Bool} {V : Finset I}
    (r : Record M W U o a rank γ id v y₀)

variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {C : ℝ} {J₂ : Job F (Last.Request F) Last.Answer}
    (basis : Fare.Basis N Q₀ R g G H₁ ε) (settings : Phase.Settings N R g ε v H₀)
    (service : Last.Sound J₂ ε C) (vol : Tax.Volume R g o a s₀ W₀)
    (pr : Phase.Progress M W U V o a c rank γ id v N R g ε H₀ s₀ thin sum bill)
    (units : W.card ≤ R)
    (close : s₀.1.1.1 < g → Board.Within (remaining M o a U) rank o a (W \ U) ∅)

def fee (v : View F) (y : Port.Answer) (D : Port.Factors F) (ε : ℝ) (N : ℕ) :=
   clearFee v 0 0 false y D ε + 4*N+6

include settings r
theorem fee_paid (p : Cargo.Work ε X₀ R (Port.width D₀)) :
    fee v y₀ D₀ ε N ≤ Cargo.tariff (capacity v) X₀ N 0 := by
  have d : (lot v y₀).1+1 ≤ R+1 := by have := settings.lim.rows;have := r.limit;omega
  have sm : ⌈Vault.sampling ε ((lot v y₀).1+1) (Port.width D₀) ((roster v y₀).1+1)⌉₊ ≤
      X₀*((roster v y₀).1+1) :=
    Nat.ceil_le.mpr (by rw [Nat.cast_mul]; exact p.2.2 _ _ d)
  have t := r.room
  have w := settings.room
  have a : (roster v y₀).1+1 ≤ N := by omega
  have b := sm.trans (Nat.mul_le_mul_left X₀ a)
  have c := Nat.mul_le_mul (d.trans p.1) a
  have h := p.1
  have n := Nat.mul_le_mul_right N (show 1 ≤ X₀ by omega)
  have l := Nat.mul_le_mul_right (X₀*N) (show 128 ≤ 128*TF.scale (capacity v) by
    have := Cargo.scale_one (capacity v)
    omega)
  unfold fee clearFee Vault.toll Cargo.tariff
  simp only [Bool.false_eq_true, if_false, Nat.mul_zero,Nat.add_zero]
  omega

end NR15.Root.Board.Exit
