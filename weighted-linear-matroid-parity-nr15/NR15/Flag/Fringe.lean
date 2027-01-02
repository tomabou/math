import NR15.Flag.BundleBlock

/-! Enumerate all single-color additions in one prefix, in their
final order. Old slots and their label pointers are never renamed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

namespace Fringe
variable {x : Packet} {u : Bool} {p q : ℤ} {a b k l : ℕ} {r : Mem ℤ}


abbrev Input := (Packet × ℕ × ℕ) × (ℤ × ℤ) × Mem ℤ
def old (y : Input) := y.1.1
def base (y : Input) := y.1.2.1
def size (y : Input) := y.1.2.2
def width (y : Input) := size y + Bundle.count (old y)
def start (y : Input) := y.2.1.1
def stop (y : Input) := y.2.1.2
def rate (y : Input) := y.2.2
def key (y : Input) (i : ℕ) :=
  if i < size y then base y+i else name (old y) (i-size y)
def hue (y : Input) (i : ℕ) :=
  if i < size y then false else black (old y) (i-size y)
def amount (y : Input) (i : ℕ) :=
  (if i < size y then rate y i else price (old y) (i-size y)+start y)-stop y
def record (y : Input) (i : ℕ) :=
  if i < size y then base y+i else token (old y) (i-size y)
def finish (y : Input) : Packet :=
  ((width y,tab 0 (width y) (key y)),tab false (width y) (hue y),
    tab 0 (width y) (amount y),tab 0 (width y) (record y))

variable {y : Input}

theorem left (h : i < size y) :
    name (finish y) i = base y+i ∧ black (finish y) i = false ∧
    price (finish y) i = rate y i-stop y ∧ token (finish y) i = base y+i := by
  have t : i < width y := h.trans_le (Nat.le_add_right _ _)
  simp only [finish,name,black,price,token,tab_in _ _ t,key,hue,amount,record,if_pos h,
    and_self]

theorem right (h : i < Bundle.count (old y)) :
    name (finish y) (size y+i) = name (old y) i ∧
    black (finish y) (size y+i) = black (old y) i ∧
    price (finish y) (size y+i) = price (old y) i+start y-stop y ∧
    token (finish y) (size y+i) = token (old y) i := by
  have t : size y+i < width y := Nat.add_lt_add_left h _
  simp only [finish,name,black,price,token,tab_in _ _ t,key,hue,amount,record,
    if_neg (not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,and_self]

theorem paid {a : ι → Input} (t : Budget T) (m : ∀ i, (width (a i):ℝ) ≤ T i) :
    Paid F a (finish ∘ a) T := by
  have z := (show Fixed F width by circuit)
  exact ((z.paid a t).pair
    (z.payTab (Fixed.num 0) (show Fixed F (fun x : Input × ℕ => key x.1 x.2) by circuit) a t m)).pair
    ((z.payTab (Fixed.bit false) (show Fixed F (fun x : Input × ℕ => hue x.1 x.2) by circuit) a t m).pair
      ((z.payTab (Fixed.int 0) (show Fixed F (fun x : Input × ℕ => amount x.1 x.2) by circuit) a t m).pair
        (z.payTab (Fixed.num 0) (show Fixed F (fun x : Input × ℕ => record x.1 x.2) by circuit) a t m)))

end Fringe
end NR15.Flag.Ordered.Bundle

