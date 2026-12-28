import GMP.Queries.Tracks.Commit

/-!
# Paying for a tour update

A fixed multiple of the phase length bounds the list for a short
update. In other regimes the same calculation applies to a larger
list. The depth is chosen once, even when no pivot is ultimately
made.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

def capacity (k : ℕ) := 64*k+1
def cost (w : ℕ) := pay 65 (Bounds.bits w) 32

theorem pay_bounds {k q : ℕ} (pos : 0 < k) (few : q ≤ 32*k) (w : ℕ) :
    pay (capacity k) (Bounds.bits w) q ≤ k * cost w := by
  let x := Bounds.bits w
  have le : pay (capacity k) x q ≤ pay (capacity k) x (32*k) := by
    unfold pay appendCost updateWork
    gcongr
  refine le.trans ?_
  change pay (capacity k) x (32*k) ≤ k * pay 65 x 32
  unfold pay capacity appendCost History.budget History.account History.rate updateWork
  have a := Nat.le_mul_of_pos_left x pos
  have b := Nat.le_mul_of_pos_left (x^2) pos
  ring_nf at a b ⊢
  omega

theorem cost_poly : Poly cost := by
  have m := Bounds.bits_poly
  have a := Bounds.comp travel_poly m
  have b := (Poly.const 32).mul (((Poly.const 2).mul (a.add (.const 3))).add (.const 11))
  have x' := ((Poly.const (58+17*32)).add b).add (.const (139*(2*32+1)))
  have v := x'.add (m.mul (.const (126+144*(2*32+1))))
  have u := (Poly.const 65).mul ((Poly.const 91).add ((Poly.const 96).mul m))
  have r := ((Poly.const 113).add ((Poly.const 84).mul m)).add u
  have h := (Poly.const 7).add (m.mul r)
  exact (((v.add h).add (.const 4)).add (.const 6)).add (.const (8*32))

theorem clock_bound (w : ℕ) :
    Bounds.bits w ≤ Schedule.width Bounds.exponent w := by
  unfold Bounds.bits Schedule.width bitCount Bounds.exponent
  omega

theorem capacity_le {k : ℕ} (pos : 0 < n) (room : k ≤ n*(n+1)) :
    (n+1)*capacity k ≤ 2^Bounds.bits (Time.width n) := by
  have p : n+1 ≤ 2*n := by omega
  have r : 1 ≤ n^2 := Nat.pow_pos pos
  have b : capacity k ≤ 129*n^2 := by
    have h := room.trans (Nat.mul_le_mul_left n p)
    unfold capacity
    ring_nf at h ⊢
    omega
  calc
    _ ≤ 2*n*(129*n^2) := Nat.mul_le_mul p b
    _ = 258*n^3 := by ring
    _ ≤ 2^32*n^32 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
    _ = (2*n)^32 := (mul_pow _ _ _).symm
    _ ≤ (2^Time.width n)^32 := Nat.pow_le_pow_left (Bounds.enough n) _
    _ = _ := by rw [← pow_mul,Bounds.bits,Nat.mul_comm]

theorem depth_enough {ℓ N : ℕ} (h : Bounds.Input n m ℓ N) :
    room n m ≤ 2^Bounds.bits (Time.width n) := by
  apply (Bounds.length_ge n m).trans
  apply h.size_pow.trans
  unfold Bounds.room Bounds.bits
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GMP.Queries.Tracks
