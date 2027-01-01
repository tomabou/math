import FastLDMI.Leap.Loop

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

open Hunt.Code Grove.Code
variable {k n A B : ℕ} {r w : Report V K}

def allowance (A n B : ℕ) (C : Finset V) (x : Store V K) (u : ℤ) (s : Report V K) : ℤ :=
  ((n:ℤ)+1)*s.log.length + 2*Meter.released A n B C x s.store u +
    pairs x.m C - pairs s.store.m C

def bill (v : Axis V) (C : Finset V) (x : Store V K) (u : ℤ) (s : Report V K)
    (time : ℕ) :=
  ((time:ℤ) ≤ 9 + 260000*((v.len:ℤ)+1)^2*s.log.length) ∧
  ∀ A B, (time:ℤ) ≤ 9 + 260000*allowance A v.len B C x u s

theorem pair_bound (v : Axis V) (C : Finset V) (m : V → V) :
    pairs m C ≤ v.len^2 := by
  have g : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  have p (i : V) : (∑ j ∈ C, if m i ≠ m j then (1:ℕ) else 0) ≤ v.len := by
    have b := sum_le_sum (s:=C) (f:=fun j => if m i ≠ m j then (1:ℕ) else 0)
      (g:=fun _ => 1) (by intro j e; dsimp only; split <;> decide)
    exact b.trans (by simpa using g)
  exact (sum_le_sum (s:=C) (fun i _ => p i)).trans (by
    simpa [pow_two] using Nat.mul_le_mul_right v.len g)

theorem paid_zero (v : Axis V) (C : Finset V) (x : Store V K) (f : V → K) :
    bill v C x 0 (stop x f) 9 := by
  simp [bill,allowance,stop,Meter.released,Meter.credit_refl]

theorem paid_hit (v : Axis V) (z : Scene P C x L) (r : High C x p f h) (s : 0 < u)
    (b : n ≤ 2600*(v.len+1)) :
    bill v C x u (after u (Code.outcome C x h f u)) n := by
  constructor
  · change (n:ℤ) ≤ 9+260000*((v.len:ℤ)+1)^2*1
    have w : (n:ℤ) ≤ 2600*((v.len:ℤ)+1) := by omega
    nlinarith
  intro A B
  have a := Meter.released_nonneg A v.len B s.le (r.lift z s).shift
  change (n:ℤ) ≤ 9+260000*(((v.len:ℤ)+1)*1+
    2*Meter.released A v.len B C x (soar C x h f u) u + pairs x.m C - pairs x.m C)
  omega


end
end FastLDMI.Leap.Code
