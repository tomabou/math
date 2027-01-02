import NR15.Root.PartOps

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {P : ℕ} {x w z : Cursor F} {b B₀ : Blocks} {d r : ℕ}
local notation "sz" => Fintype.card I

def letter (D : ℕ) := 20000000*(logFactor (D+1))^2
def scale (D r n h : ℕ) := letter D * r * (max n 1) * (h+1)
def grant (D : ℕ) (χ : I → Bool) (h : ℕ) (S : Finset I) :=
  2*credit χ S + letter D * R χ * S.card * h

theorem grant_split (D h : ℕ) (χ : I → Bool) (v : S ⊆ T) :
    grant D χ h T = grant D χ h S + grant D χ h (T \ S) := by
  rw [grant,grant,grant,credit_split χ v,card_sdiff_of_subset v]
  have y := Nat.add_sub_of_le (card_le_card v)
  conv_lhs => arg 2; rw [← y]
  ring

theorem log_positive (P : ℕ) : 1 ≤ logFactor (P+1) :=
  (show 1 = Nat.log 2 2 from by decide).trans_le (Nat.log_mono_right (by omega))

theorem setup_bound (D i r : ℕ) (l : i ≤ D) (s : 0 < r) :
    startCost (i+1) r + 2*(8*(i*r+(r-1)*(i+1))) + 1 ≤ letter D*r*max i 1 := by
  let y := logFactor (D+1)
  let M := max i 1
  have a : 1 ≤ y := log_positive D
  have u : DNS.ticks (i+1) ≤ 2*y := by
    have b : logFactor (i+1) ≤ y := Nat.log_mono_right (by omega)
    rw [DNS.ticks]
    omega
  have w : (i+1)*r ≤ (2*M)*r := Nat.mul_le_mul_right _ (by unfold M; omega)
  have p : 1 ≤ M*r := Nat.mul_pos (by unfold M; omega) s
  have d : startCost (i+1) r ≤
      2*y*(700000*(3*y)*(2*M*r)+1) :=
    Nat.mul_le_mul u (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) w) _)
  have e : 1 ≤ y*(M*r) := Nat.mul_pos a p
  have m : y*(M*r) ≤ y^2*(M*r) := Nat.mul_le_mul_right _ (by nlinarith)
  have b : y ≤ y*(M*r) := Nat.le_mul_of_pos_right _ p
  have c : M*r ≤ y*(M*r) := Nat.le_mul_of_pos_left _ a
  have g : (r-1)*(i+1) ≤ 2*M*r :=
    (Nat.mul_le_mul_right _ (Nat.sub_le r 1)).trans (by rw [Nat.mul_comm]; exact w)
  have j : i*r ≤ M*r := Nat.mul_le_mul_right _ (le_max_left ..)
  change _ ≤ 20000000*y^2*r*M
  linarith only [g,j,e,m,b,c,d]

theorem grant_full (v : sz ≤ P) (χ : I → Bool) (d : ℕ) :
    startCost (N I) (R χ) + (grant P χ d univ + 1) ≤ scale P (R χ) sz d := by
  have a := setup_bound P sz (R χ) v (Nat.succ_pos _)
  have y := Nat.mul_le_mul_right d
    (Nat.mul_le_mul_left (letter P*R χ) (le_max_left sz 1))
  rw [grant,credit,card_univ,scale]
  simp only [R,N,Nat.add_sub_cancel] at *
  linarith only [a,y]

end NR15.Root.Partition
