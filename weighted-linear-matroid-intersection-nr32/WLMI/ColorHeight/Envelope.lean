import WLMI.ColorHeight.Machinery
import WLMI.ThreadBits.TransferBounds
import WLMI.ProductBits.TraceProducts

/-! # A single polynomial bound over all descendant sizes and both interpreters

The data type includes the machine itself, so a witness obtained by projection from
`Cap` must work uniformly over all fields, machines, and legal descendant sizes.
The machine's scalar overhead and the height of the original table are the only
machine-specific quantities admitted as generators of this class.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers WLMI.Skin
set_option maxHeartbeats 900000

structure Sample where
  K : Type
  [field : Field K]
  [dec : DecidableEq K]
  C : Machine K
  i : ℕ
  n : ℕ
  r : ℕ
  L : ℕ
  b : ℕ
  hn : 0 < n
  hr : 0 < r
  len : n ≤ i
  rank : r ≤ i
  count : samples L ≤ i
  loss : C.g.loss ≤ i
  size : b ≤ Transfer.ceiling i

attribute [instance] Sample.field Sample.dec

def Cap (f : Sample → ℕ) := ∃ p, Poly p ∧ ∀ x, f x ≤ p x.i

namespace Cap
variable {f g : Sample → ℕ}

def upper (h : Cap f) := h.choose
theorem poly (h : Cap f) : Poly h.upper := h.choose_spec.1
theorem holds (h : Cap f) (x : Sample) : f x ≤ h.upper x.i := h.choose_spec.2 x
theorem weaken (h : Cap g) (e : ∀ x, f x ≤ g x) : Cap f :=
  ⟨_, h.poly, fun x => (e x).trans (h.holds x)⟩
theorem const (m : ℕ) : Cap (fun _ => m) := ⟨_, Poly.const m, fun _ => le_rfl⟩
theorem i : Cap (fun x => x.i) := ⟨_, Poly.id, fun _ => le_rfl⟩
theorem n : Cap (fun x => x.n) := i.weaken Sample.len
theorem r : Cap (fun x => x.r) := i.weaken Sample.rank
theorem count : Cap (fun x => samples x.L) := i.weaken Sample.count
theorem L : Cap (fun x => x.L) := count.weaken (by intro x; unfold samples; omega)
theorem loss : Cap (fun x => x.C.g.loss) := i.weaken Sample.loss
theorem b : Cap (fun x => x.b) := ⟨_, Transfer.ceiling_poly, Sample.size⟩
theorem add (h : Cap f) (j : Cap g) : Cap (fun x => f x + g x) :=
  ⟨_, h.poly.add j.poly, fun x => Nat.add_le_add (h.holds x) (j.holds x)⟩
theorem mul (h : Cap f) (j : Cap g) : Cap (fun x => f x * g x) :=
  ⟨_, h.poly.mul j.poly, fun x => Nat.mul_le_mul (h.holds x) (j.holds x)⟩
theorem pow (h : Cap f) (e : ℕ) : Cap (fun x => f x ^ e) :=
  ⟨_, h.poly.pow e, fun x => Nat.pow_le_pow_left (h.holds x) e⟩
theorem sup (h : Cap f) (j : Cap g) : Cap (fun x => max (f x) (g x)) :=
  ⟨_, h.poly.sup j.poly, fun x => max_le_max (h.holds x) (j.holds x)⟩
theorem sub (h : Cap f) (g : Sample → ℕ) : Cap (fun x => f x - g x) :=
  h.weaken (fun _ => Nat.sub_le _ _)
theorem div (h : Cap f) (g : Sample → ℕ) : Cap (fun x => f x / g x) :=
  h.weaken (fun _ => Nat.div_le_self _ _)
theorem clog (h : Cap f) : Cap (fun x => Nat.clog 2 (f x)) :=
  h.weaken (fun _ => ProductBits.Ordinary.depth_le (by decide))
theorem padded (h : Cap f) : Cap (fun x => 2 ^ Nat.clog 2 (f x)) := by
  apply ((const 1).add ((const 2).mul h)).weaken
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  exact (MM.padded_side (by decide) (Nat.pos_of_ne_zero hx)).trans (Nat.le_add_left _ _)

end Cap

macro "cap_atoms" : tactic => `(tactic|
  first | exact Cap.i | exact Cap.n | exact Cap.r | exact Cap.count | exact Cap.L | exact Cap.loss | exact Cap.b | apply Cap.const | assumption)

macro "cap_op" : tactic => `(tactic|
  first | apply Cap.add | apply Cap.mul | apply Cap.sup | apply Cap.sub | apply Cap.div | apply Cap.pow | apply Cap.padded | apply Cap.clog)

macro "cap_bound" : tactic => `(tactic|
  repeat' (with_reducible (first | cap_atoms | cap_op)))

theorem rapidLength : Cap fun x => Rapid.length (x.n+x.n) := by
  unfold Rapid.length Rapid.bins
  cap_bound

theorem tiersDigits : Cap fun x => digits x.L := by
  unfold digits stride
  cap_bound

end WLMI.ThreadBits.Digits
