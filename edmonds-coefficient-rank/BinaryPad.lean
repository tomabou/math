import SCGates
import SCBinary

/-!
# Reading rational input at its given width

Each rational is supplied by a sign and two binary words, one per
magnitude. The width w is an input bound. The much larger working
width is filled by a circuit. No large zero-padded words are assumed
to be part of the instance given to the program.
-/

set_option autoImplicit false
namespace BoundedRank.Binary.Input
open BoundedRank.Binary.Circuit

variable {w v H : ℕ}

abbrev Cell (w : ℕ) := Signed w × Bits w

/-- The external encoding, with the denominator always positive. -/
def pack (w : ℕ) (x : ℚ) : Cell w :=
  ((decide (x.num < 0), fromNat w x.num.natAbs), fromNat w x.den)

def resize : {w : ℕ} → (v : ℕ) → Bits w → Bits v
  | _, 0, _ => ()
  | 0, v+1, _ => blank (v+1)
  | _+1, v+1, x => put (low x) (resize v (high x))

theorem resize_value (le : w ≤ v) (x : Bits w) : value (resize v x) = value x := by
  induction w generalizing v with
  | zero =>
    cases v with
    | zero => rfl
    | succ v => exact value_blank (v+1)
  | succ w ih =>
    cases v with
    | zero => omega
    | succ v => rw [resize, value_put, ih (by omega), value_succ x]

def widen (H : ℕ) (u : Cell w) : Fraction H :=
  ((u.1.1,resize (2*H+2) u.1.2),(false,resize (2*H+2) u.2))

theorem represents {x : ℚ} (len : ratBits x ≤ w) (fit : w ≤ H) :
    Rep x (widen H (pack w x)) := by
  unfold ratBits at len
  have le : w ≤ 2*H+2 := by omega
  have n := (resize_value le (fromNat w x.num.natAbs)).trans
    (value_fromNat (Nat.size_le.mp (show x.num.natAbs.size ≤ w by omega)))
  have d := (resize_value le (fromNat w x.den)).trans
    (value_fromNat (Nat.size_le.mp (show x.den.size ≤ w by omega)))
  refine ⟨n,d,?_⟩
  have e : signed (widen H (pack w x)).1 = x.num := by
    simp only [signed,widen,pack,n,decide_eq_true_eq]
    split <;> omega
  have f : signed (widen H (pack w x)).2 = x.den := by
    simp [signed,widen,pack,d]
  rw [eval,e,f,Int.cast_natCast,Rat.num_div_den]

noncomputable section

def fill (X : Type) : (v : ℕ) → Circuit (fun _ : X => blank v) (2*v+1)
  | 0 => unit _
  | v+1 => ((Circuit.bit false).cons (fill X v)).weaken (by omega)

def copy : (w v : ℕ) → Circuit (@resize w v) (5*v+1)
  | _, 0 => unit _
  | 0, v+1 => (fill _ (v+1)).weaken (by omega)
  | w+1, v+1 =>
    let x := arg (Bits (w+1))
    (x.head.cons (x.tail.feed (copy w v))).weaken (by omega)

def padCost (H : ℕ) := 2 * (5*(2*H+2)+1) + 12

def pad (w H : ℕ) : Circuit (@widen w H) (padCost H) :=
  let x := arg (Cell w)
  let t := copy w (2*H+2)
  let a := x.fst.fst.pair (x.fst.snd.feed t)
  let b := (Circuit.bit false).pair (x.snd.feed t)
  (a.pair b).weaken (by unfold padCost; omega)

end
end BoundedRank.Binary.Input
