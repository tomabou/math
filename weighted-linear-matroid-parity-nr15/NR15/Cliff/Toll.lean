import NR15.Cliff.First
import NR15.Jetty.Tax
import NR15.Slope.Aggregate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cliff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Ledge
open NR15.Flag.Aux NR15.Root.High NR15.Root.High.Logbook NR15.Tangent
open NR15.Flag
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR53.Phys.Bands.Level (boundary depth)
open NR15.Tier.Fold (Slot Body top hub)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b N R H k : ℕ}
  {x y : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ} {u : Log}
  {p : Mouth.Scale} {a c : Node n} {f g h : Replace.Packet F}
  {e : Fin m ↪ Fin n} {fee v : Fin m → ℕ}
local notation "L₀" => Level.count x
local notation "A" => nodes n x
local notation "bd" => fun z : Fin n => boundary x i.val z.val
local notation "edge₀" => second x (Level.count x) Z
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 380000
variable {C : Finset (Node n)}

variable {μ : Fin m → Prop}


open NR53.Repair.Actual.Forest
open NR15.Slope
variable {owner : Fin n → Fin n} {S : Set (Fin n)} {W : ℕ}

theorem entire : (∑ i : Fin n, Mouth.value p i.val) ≤
    p.1.1*p.2.1 + 2*p.1.2*n := by
  let a := (univ : Finset (Fin n)).filter fun i => i.val < p.2.1
  have b : #a ≤ p.2.1 := by
    rw [←card_range p.2.1]
    exact card_le_card_of_injOn Fin.val (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      Fin.val_injective.injOn
  have t (j : Fin n) : Mouth.value p j.val = (if j.val < p.2.1 then p.1.1 else 0) + 2*p.1.2 := by
    unfold Mouth.value;split <;> simp
  simp only [t,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  rw [mul_comm _ p.1.1,mul_comm n]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _

theorem collect (p : Mouth.Scale) (owner : Fin n → Fin n) (S : Set (Fin n)) :
    (∑ j : Fin n, Mouth.value p j.val * Review.tollAt owner S j) =
      8 * ∑ i ∈ S.toFinset, Mouth.mass p (bundle owner i) := by
  have t (j : Fin n) : Review.tollAt owner S j =
      8 * #(S.toFinset.filter fun i => owner j = owner i) := by
    unfold Review.tollAt
    congr 2
    ext i
    simp [eq_comm]; intro; rfl
  simp only [t,card_filter,mul_left_comm (Mouth.value p _) 8]
  rw [←mul_sum]
  congr 1
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Mouth.mass,←sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,Set.mem_toFinset]
  rfl

theorem toll (h : ∀ i ∈ S, #(bundle owner i).toFinset ≤ W ∧
    #((bundle owner i).toFinset.filter fun j => j.val < p.2.1) ≤ H) :
    (∑ j : Fin n, Mouth.value p j.val * Review.tollAt owner S j) ≤
      8 * #S.toFinset * (p.1.1*H + 2*p.1.2*W) := by
  rw [collect,mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans (b:=∑ _i ∈ S.toFinset, (p.1.1*H + 2*p.1.2*W)) ?_ (by simp)
  apply sum_le_sum
  intro i m
  rw [Mouth.measure]
  have v := h i (Set.mem_toFinset.mp m)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ v.2) (Nat.mul_le_mul_left _ v.1)


end NR15.Cliff
