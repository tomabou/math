import NR15.Cliff.Spread
import NR15.Cliff.Flat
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


def hits (e : Fin m ↪ Fin n) (x : Cabinet F) (C : Finset (Node n)) (j : Fin m) :=
  C.filter fun a => e j ∈ Aux.region x a

theorem total (w : Census e x Z p) (h₀ : ∀ a ∈ C, a ∈ A ∧ Disjoint (Aux.region x a : Set (Fin n)) Z) :
    (∑ a ∈ C, Aux.scaled p.1.1 p.1.2 x a) =
      ∑ j : Fin m, Mouth.value p j.val * #(hits e x C j) := by
  simp only [hits,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro a m
  rw [w.weigh (h₀ a m).1 (h₀ a m).2,Mouth.mass,←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_support]

theorem limit (w : Census e x Z p) (s : Level.Sound n x)
    (h₀ : ∀ a ∈ C, a ∈ A ∧ listed x a ∧ Disjoint (Aux.region x a : Set (Fin n)) Z ∧ early x Z pay a)
    (r₀ : ∀ j, pay (e j) = fee j) :
    (∑ a ∈ C, Aux.scaled p.1.1 p.1.2 x a) ≤
      7 * (∑ j : Fin m, Mouth.value p j.val) + ∑ j : Fin m, Mouth.value p j.val * fee j := by
  rw [total w (fun a h => ⟨(h₀ a h).1,(h₀ a h).2.2.1⟩),
    mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_comm 7,←mul_add,←r₀]
  apply Nat.mul_le_mul_left
  apply narrow s
  intro a h
  obtain ⟨d,b⟩ := mem_filter.mp h
  exact ⟨b,(h₀ a d).2⟩


end NR15.Cliff
