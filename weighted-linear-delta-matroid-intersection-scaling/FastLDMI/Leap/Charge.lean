import FastLDMI.Leap.Bill

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code hiding Result
open Grove.Code
variable {v : Axis V}
variable {k n l0 n₀ n₁ A B : ℕ} {r : Result V K} {w : Report V K}

theorem allowance_add (A n B : ℕ) (C : Finset V) (x : Store V K)
    (r : Result V K) (u : ℤ) (w : Report V K) :
    allowance A n B C x (1+u) (enter r w) = Meter.cost A n B C x r.store 1 +
      allowance A n B C r.store u w := by
  unfold allowance Meter.cost Meter.work Meter.released
  simp only [enter,List.length_cons,Nat.cast_add,Nat.cast_one]
  rw [Meter.credit_add (y:=Meter.top A C r.store)]
  simp only [Meter.top]
  ring

theorem paid_tick (h₀ : n₀ ≤ 82000*(v.len+1+pairs x.m C+pairs r.store.m C))
    (h₁ : bill v C r.store u w n₁)
    (h₂ : n ≤ 100*(v.len+1) + n₀ + n₁) (z : Meter.Shift C x r.store 1) :
    bill v C x (1+u) (enter r w) n := by
  constructor
  · have a := pair_bound v C x.m
    have b := pair_bound v C r.store.m
    have c : (n₀:ℤ) + 100*((v.len:ℤ)+1) ≤ 260000*((v.len:ℤ)+1)^2 := by
      have g : (n₀:ℤ) ≤ 82000*((v.len:ℤ)+1+(v.len:ℤ)^2+(v.len:ℤ)^2) := by rw [← Nat.cast_pow]; omega
      nlinarith
    simp only [enter,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have := h₁.1
    omega
  intro A B
  rw [allowance_add]
  have g : (v.len:ℤ)+1+pairs x.m C+pairs r.store.m C ≤ Meter.cost A v.len B C x r.store 1 :=
    Meter.work_unit v.len B (z.top A (by decide))
  have := h₁.2 A B
  omega

structure Runs (v : Axis V) (P : Input V K) (C : Finset V) (h : V)
    (x : Store V K) (L : Matrix V V K) (p : ℤ) (f : V → K) (u : ℤ)
    (t : Pulse (Report V K)) : Prop where
  log : ∃ M, Trace P C h x L p f u t.val M
  charge : bill v C x u t.val t.time


end
end FastLDMI.Leap.Code
