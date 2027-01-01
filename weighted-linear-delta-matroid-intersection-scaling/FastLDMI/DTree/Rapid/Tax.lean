import FastLDMI.DTree.Rapid.Cross

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Recurrence of the balanced batch pass

Each internal square uses only its own local coordinates. Ancestors
also pay a linear scan of the slot list per internal node.
-/

def depth (n : ℕ) := if n ≤ 1 then 1 else Nat.log 2 (n-1)+2

theorem depth_lt (a : 2 ≤ n) (e : 2*m ≤ n+1) : depth m + 1 ≤ depth n := by
  rw [depth,depth,if_neg (show ¬n ≤ 1 by omega)]
  split
  · omega
  have u := Nat.log_mono_right (b:=2) (show (m-1)*2 ≤ n-1 from by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at u
  omega

theorem depth_le (a : m ≤ n) : depth m ≤ Nat.log 2 n+2 := by
  have e := Nat.log_mono_right (b:=2) (show m-1 ≤ n by omega)
  unfold depth
  split <;> omega

def tax (n m s : ℕ) := 2000*((2*s-1)*(n+1) + depth s*(m+1)^2)

theorem tax_pos : 2000 ≤ tax n m k := by
  have a : 1 ≤ depth k := by unfold depth;split <;> omega
  have t : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold tax
  exact Nat.le_mul_of_pos_right _ ((show 0 < depth k*(m+1)^2 from
    Nat.mul_pos a t).trans_le (Nat.le_add_left ..))

theorem joined {i j a b : ℕ} (x : 0 < i) (y : 0 < j) (e : i ≤ j) (q : j ≤ i+1)
    (u : 2*i ≤ a) (v : 2*j ≤ b) :
    tax n a i + tax n b j + crossFee n (a+b) + (6+10*(i+j) + (6+14*((i+j)/2)) + 60)
      ≤ tax n (a+b) (i+j) := by
  have r := depth_lt (show 2 ≤ i+j by omega) (m:=i) (by omega)
  have s := depth_lt (show 2 ≤ i+j by omega) (m:=j) (by omega)
  have t : (a+1)^2 + (b+1)^2 ≤ (a+b+1)^2 := by
    linarith only [Nat.mul_le_mul (show 1 ≤ a by omega) (show 1 ≤ b by omega)]
  have f : depth i * (a+1)^2 + depth j * (b+1)^2 + (a+b+1)^2 ≤
      depth (i+j) * (a+b+1)^2 := by
    have c := Nat.mul_le_mul_right ((a+1)^2) (show depth i ≤ depth (i+j)-1 by omega)
    have d := Nat.mul_le_mul_right ((b+1)^2) (show depth j ≤ depth (i+j)-1 by omega)
    rw [show depth (i+j) = (depth (i+j)-1)+1 by omega,add_mul,one_mul]
    refine Nat.add_le_add_right ((Nat.add_le_add c d).trans ?_) _
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ t
  have k : (2*i-1)*(n+1)+(2*j-1)*(n+1)+(n+1) = (2*(i+j)-1)*(n+1) := by
    rw [← add_mul,← Nat.succ_mul,Nat.succ_eq_add_one,show 2*i-1+(2*j-1)+1 = 2*(i+j)-1 by omega]
  have z : (6+10*(i+j) + (6+14*((i+j)/2)) + 60) ≤ 1000*((n+1)+(a+b+1)^2) := by
    have l : a+b+1 ≤ (a+b+1)^2 := by nlinarith
    omega
  unfold tax crossFee
  omega

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq V] [DecidableEq K] [DecidableEq T] [DecidableEq R] in
theorem tax_single (p : Online.Layout g T R) (j : I) :
    30+39*(p.rows j).len ≤ tax p.slots.len (mass g [j]) [j].length := by
  rw [Index.length]
  change 30+39*Fintype.card (Part g j) ≤ 2000*(1*(p.slots.len+1)+1*(2+Fintype.card (Part g j)+0+1)^2)
  nlinarith

end Rapid

end
end FastLDMI.DTree
