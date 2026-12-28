import GMP.Near.Geo.Edit
import GMP.Near.Geo.Bits

/-!
# Lower bounds by binary lifting

The next prefix is obtained by one scalar comparison at the
candidate midpoint. The number of computed radix powers and the
number of calls to the test depend only on the supplied depth.
-/

namespace GMP.Near.Geo

open GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

def advance (f : ℕ → Bool) (a p : ℕ) :=
  2*a + (f ((2*a+1)*p)).toNat

def lift (h : ℕ) (f : ℕ → Bool) :=
  Micro.sweep (fun i a => advance f a (2^(h-i-1))) 0 h

theorem advance_eq {u : ℕ} {f : ℕ → Bool} (ok : ∀ j, f j = true ↔ j ≤ u) (d : ℕ) :
    advance f (high u (d+1)) (2^d) = high u d := by
  rw [advance,next_high]
  let j := (2*(high u d/2)+1)*2^d
  have yes : f j = true ↔ 2*(high u d/2)+1 ≤ high u d :=
    (ok j).trans (Nat.le_div_iff_mul_le (two_pos _)).symm
  change _ + (f j).toNat = _
  cases eq : f j with
  | false =>
    have no := mt yes.mpr (show f j ≠ true by rw [eq]; decide)
    rw [Bool.toNat_false]
    omega
  | true =>
    have good := yes.mp eq
    rw [Bool.toNat_true]
    omega

theorem lift_eq {u h : ℕ} {f : ℕ → Bool} (small : u < 2^h)
    (ok : ∀ j, f j = true ↔ j ≤ u) : lift h f = u := by
  have step (i : ℕ) (hi : i ≤ h) :
      Micro.sweep (fun k a => advance f a (2^(h-k-1))) 0 i = high u (h-i) := by
    induction i with
    | zero => exact (Nat.div_eq_of_lt small).symm
    | succ i ih =>
      rw [Micro.sweep,ih (by omega),show h-i = h-(i+1)+1 by omega,
        show h-(i+1)+1-1 = h-(i+1) by omega]
      exact advance_eq ok _
  simpa only [lift,Nat.sub_self,high_zero] using step h le_rfl

variable {X : Type} {w n : X → ℕ} {q : X × ℕ → Bool}

def update (q : X × ℕ → Bool) (z : (X × ℕ × ℕ) × ℕ) :=
  let y := (2*z.1.2.2+1)*z.2
  2*z.1.2.2 + (q (z.1.1,y)).toNat

def updateFormula (a : Formula Bit q) : Formula Bit (update q) := by fixed_formula [a]

def liftCode (h : Formula Bit n) (cost : Poly w n) (test : Formula Bit q) :
    Code w (fun x => lift (n x) (fun j => q (x,j))) := by
  let sub : X × ℕ × ℕ → ℕ := fun z => n z.1-z.2.1-1
  let width : X × ℕ × ℕ → ℕ := fun z => w z.1
  have bits : Poly width sub := (cost.change Prod.fst (fun _ => le_rfl)).mono (by
    intro z
    unfold sub
    omega)
  let digit : Code width sub := Code.fixed width (by unfold sub; fixed_formula [h])
  let power := (Code.number width 2).pow digit bits
  exact (Code.fixed w h).loop cost (Code.number w 0) (power.after (updateFormula test))

end GMP.Near.Geo
