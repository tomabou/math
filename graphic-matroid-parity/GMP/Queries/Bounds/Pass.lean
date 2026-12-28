import GMP.Queries.Bounds.Setup
import GMP.Queries.Posts

/-!
# Charging one comparison service

The principal uses the actual size and stack width. The two scalar
arguments to `rate` pay respectively for the comparison device and
for the local decoding of a hit, pair classification, or repair.
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Structures GMP.Shell.Meta Levels Classes Posts
open Keys (Bit)

variable {n m ℓ p w b c d A : ℕ}

def rate (b c d : ℕ) := cost b c + (2*(findCost b c+10)+8) + d + 200
def stamp (A b c d : ℕ) := A * rate b c d

theorem debit_bound (b c d : ℕ) (pos : 0 < A) : cost b (A*c)+80 ≤ stamp A b c d := by
  have base : cost b (A*c) ≤ A * cost b c := by
    have le := Nat.le_mul_of_pos_left (cost b 0) pos
    unfold cost tariff at *
    ring_nf at *
    omega
  have r := Nat.mul_le_mul_left A (show cost b c+80 ≤ rate b c d by unfold rate; omega)
  rw [Nat.mul_add] at r
  exact (Nat.add_le_add base (Nat.le_mul_of_pos_left _ pos)).trans r

theorem read_bound (b c d : ℕ) (pos : 0 < A) :
    2*(findCost b c+10)+8 + d + 80 ≤ stamp A b c d :=
  (show _ ≤ rate b c d by unfold rate; omega).trans (Nat.le_mul_of_pos_left _ pos)

def allowance (M k : ℕ) := (20*M+400)*k

theorem reserve_bound {M h k : ℕ} (pos : 0 < k) (len : h ≤ k)
    (a : cost b (A*c)+80 ≤ M) (e : d ≤ M) :
    repairCost b (A*c)+5+(d+4+((6*M+66)*(h+1)+80)) ≤ allowance M k := by
  have q := Nat.mul_le_mul_left (6*M+66) (show h+1 ≤ k+k by omega)
  have z := Nat.le_mul_of_pos_right (8*M+268) pos
  unfold repairCost allowance
  ring_nf at q z ⊢
  omega

variable {R Y V : Type} {f : System R Y}

def t (n _m ℓ p : ℕ) := frame (Time.width n) ℓ p

/-- All data except for the protocol and the comparison program. -/
structure Local (R : Type) (n m : ℕ) where
  zero : R
  scalar : Scalar Bit R
  level : Fin (numRows n m) → ℕ
  unpaired : ArrayOf R → ℕ
  charge : ℕ

variable {v : Kind} {P : Log V R Y}

abbrev Complete (f : System R Y) (P : Log V R Y) (n m ℓ p : ℕ) (v : Kind) :=
  let w := Time.width n
  let s := t n m ℓ p
  let N := entries n m w
  Epoch.Supports f P N (Schedule.width exponent w) (Schedule.budget s v exponent N) s.A s.T s.T

theorem complete
    (a : Schedule.Runs f P (t n m ℓ p) v (entries n m (Time.width n))
      (Time.width n) exponent) : Nonempty (Complete f P n m ℓ p v) := a

def account (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p v) :
    Plan f (numRows n m) :=
  let w := Time.width n
  let k := Schedule.width exponent w
  let s := t n m ℓ p
  let price := stamp s.A (bits w) (f.price k) l.charge
  ⟨V,P,bits w,k,Schedule.budget s v exponent (entries n m w),s.A,s.T,a,
    l.zero,l.scalar,l.level,h.bits_pos,h.colors.le,price,debit_bound _ _ _ s.posA,
    allowance price (s.factor v),l.unpaired⟩

theorem local_price (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p v) :
    let π := account h l a
    π.hunt + l.charge + 80 ≤ π.price := read_bound _ _ _ (t n m ℓ p).posA

theorem positive (h : Input n m ℓ p) (v : Kind) : 0 < (t n m ℓ p).factor v := by
  cases v
  · exact h.positive
  all_goals exact Nat.one_pos

theorem local_repair (h : Input n m ℓ p) (l : Local R n m) (a : Complete f P n m ℓ p .short)
    (height : ℕ) (len : height ≤ ℓ) :
    let π := account h l a
    π.repair+(l.charge+4+(π.descent height+80)) ≤ π.savings := by
  have e := local_price h l a
  exact reserve_bound h.positive len (account h l a).priceGe (by dsimp only at e; omega)

end GMP.Queries.Bounds
