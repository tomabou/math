import FastLDMI.Arms.DNS.Procedure
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Fresh roots and heavy-path charging -/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]
    {P Q L R : List (Site V K)} {m' : ℕ} {c : Measured (Fork V K)}


def total (k m : ℕ) := 7*rate k*m^2+10
def path (k M m : ℕ) := 4*rate k*m^2+2*rate k*M*m

omit [DecidableEq K] in
theorem march_size (a : March h B s P u) : P.length+u.card ≤ s.card := by
  induction a with
  | nil => simp
  | @cons s X t l u x e m _ ih =>
    have y := card_pos.mpr (show X.zone.Nonempty from ⟨_,x.mem⟩)
    rw [e,card_union_of_disjoint m.disjoint,List.length_cons]
    omega

theorem tiny_bound (k M m : ℕ) (p : 0 < m) (q : m ≤ 2) :
    leafFee m ≤ path k M m := by
  have a := rate_big k
  have b : 1 ≤ m^2 := by nlinarith
  have c : 4*rate k ≤ 4*rate k*m^2 := Nat.le_mul_of_pos_right _ b
  simp only [leafFee,steps,List.length_cons,List.length_nil,path]
  omega

theorem roll_into {M s t u k : ℕ} (z : s ≤ t) (d : u ≤ s) :
    2*(rate k*M*s)+7*rate k*u^2+path k M t ≤ path k M (s+t) := by
  have y : 7*u^2 + 4*t^2 ≤ 4*(s+t)^2 := by nlinarith
  have n := Nat.mul_le_mul_left (rate k) y
  unfold path
  ring_nf at n ⊢
  omega

theorem small_overhead {M s j l p k : ℕ} (w : 0 < s) (d : s ≤ M)
    (c : j ≤ 44000*(s+1)^2) (f : l ≤ s) (g : p ≤ s) :
    recurseFee+j+10+(13+10*l+10*p) ≤ rate k*M*s := by
  have v : 200000*s^2 ≤ rate k*M*s := by
    rw [sq,← mul_assoc]
    have b : 200000 ≤ rate k := (by have := rate_big k;omega)
    gcongr
  rw [show recurseFee = 38 by rfl]
  nlinarith

theorem charge_chain {M s t u k x y a j l r c p : ℕ}
    (w : 0 < s) (d : s ≤ M) (z : s ≤ t) (e : u ≤ s)
    (f : l ≤ s) (g : p ≤ s)
    (b : a+y ≤ x+rate k*M*s)
    (v : j ≤ 44000*(s+1)^2) (n : c ≤ total k u) (m : r ≤ path k M t+y) :
    recurseFee+a+j+c+r+(13+10*l+10*p) ≤ path k M (s+t)+x := by
  have t := small_overhead (k := k) w d v f g
  have i := roll_into (M := M) (k := k) z e
  unfold total at n
  omega

theorem charge_start {m k p q r x : ℕ} (y : 0 < m)
    (a : p ≤ 3+(10+(4+15*m))*m)
    (b : q+x ≤ 1000*(k+1)*m^2) (c : r ≤ path k m m+x) :
    startFee+p+q+r ≤ total k m := by
  rw [show startFee = 18 by rfl]
  have z : 18+(3+(10+(4+15*m))*m)+1000*(k+1)*m^2+path k m m ≤ total k m := by
    unfold path total rate
    nlinarith [show m ≤ m^2 by nlinarith,Nat.zero_le (k*m^2)]
  omega

end FastLDMI.Arms.DNS
