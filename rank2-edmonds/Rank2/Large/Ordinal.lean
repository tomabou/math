import Rank2.Large.BinaryLabel
import Rank2.Large.FlowArray
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log

/-! Numerical names are fixed before the input is read. The decoder
for a changing table uses only entry reads and threshold comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

namespace Keys
variable {X : Type} [Fintype X]

def serial (x : Option X) := ((Fintype.equivFin (Option X)) x).val

def name (X : Type) [Fintype X] (i : ℕ) :=
  if h : i < Fintype.card (Option X) then
    (Fintype.equivFin (Option X)).symm ⟨i,h⟩
  else none

theorem serial_bound (x : Option X) : serial x ≤ Fintype.card X := by
  have h : serial x < Fintype.card (Option X) := ((Fintype.equivFin (Option X)) x).isLt
  rw [Fintype.card_option] at h
  exact Nat.le_of_lt_succ h

theorem name_serial (x : Option X) : name X (serial x) = x := by
  have h : serial x < Fintype.card (Option X) := (Fintype.equivFin (Option X) x).isLt
  rw [name,dite_eq_left h]
  exact Equiv.symm_apply_apply _ _

theorem serial_eq (x y : Option X) : serial x = serial y ↔ x = y := by
  constructor
  · intro h
    simpa only [name_serial] using congrArg (name X) h
  · exact congrArg _
end Keys

namespace Flow
open Run
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
  {u N : ℕ} {a : I → ℕ}

def readTable (I : Type) [Fintype I] [DecidableEq I] (u : ℕ) :
    Flow (Table I Index) (Table I Index) (I → ℕ) :=
  every (fun i => (readBits u 0).runOn (.atIdx .arg i)) (fun _ => 0)

theorem readTable_ok (h : K → ℕ) (ha : ∀ i, a i < 2^u) (hi : Fintype.card I ≤ N) :
    Holds (readTable I u) h a a a (N*(u*3+3)) 0 := by
  have hw (i : I) : Meets ((Code.atIdx .arg i : Code (Table I Index) _).run h a) (a i) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨t,ht,hm⟩ := every_spec (P := fun i t => t = a i) (fun i =>
    ⟨a i,rfl,(readBits_ok h (Nat.zero_le _) (by rw [Nat.zero_add]; exact ha i)).runOn (hw i)⟩)
    (fun _ => 0)
  cases funext ht
  exact hm.weaken (Nat.mul_le_mul hi (by omega)) le_rfl

def digits (N : ℕ) := Nat.log 2 N + 1

theorem digits_bound (N : ℕ) : N < 2^digits N :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem digits_mono {M N : ℕ} (h : M ≤ N) : digits M ≤ digits N :=
  Nat.succ_le_succ (Nat.log_mono_right h)

section Label
variable {J : Type} [Fintype J] [DecidableEq J] {W : Wire}

def matchLabel (i j : J) : Code W Flag :=
  Tests.both (.le (.number (Keys.serial (some i))) (.number (Keys.serial (some j))))
    (.le (.number (Keys.serial (some j))) (.number (Keys.serial (some i))))

omit [DecidableEq J] in
theorem matchLabel_ok (i j : J) (h : K → ℕ) (x : W K) :
    Tests (matchLabel i j) h x (i = j) 8 0 := by
  let a := Keys.serial (some i)
  let b := Keys.serial (some j)
  refine ((Tests.num a b h x).and (Tests.num b a h x)).iff ?_
  exact le_antisymm_iff.symm.trans ((Keys.serial_eq _ _).trans ⟨Option.some.inj,congrArg _⟩)

def findLabel (j : J) (e : Finset J) : Flow W W (Option ↥e) :=
  scan (fun k => matchLabel j k.val)

omit [DecidableEq J] in
theorem findLabel_exact (e : Finset J) (j : J) (hj : j ∈ e) (h : K → ℕ) (x : W K) :
    Holds (findLabel j e) h x x (some ⟨j,hj⟩) (Fintype.card ↥e*9) 0 := by
  obtain ⟨t,ht,hm⟩ := scan_spec (fun k : e => matchLabel_ok j k.val h x)
  cases t with
  | none => exact (ht ⟨j,hj⟩ rfl).elim
  | some i =>
    have hi : (⟨j,hj⟩ : e) = i := Subtype.ext ht
    rw [hi]
    exact hm

omit [DecidableEq J] in
theorem findLabel_ok (e : Finset J) (j : J) (hj : j ∈ e) (h : K → ℕ) (x : W K) :
    Holds (findLabel j e) h x x (some ⟨j,hj⟩) (Fintype.card J*9) 0 :=
  (findLabel_exact e j hj h x).weaken (Nat.mul_le_mul_right _ ((Fintype.card_coe e).le.trans
    (Finset.card_le_univ _))) le_rfl

end Label

end Flow

end Rank2.Large
