import Rank2.SymbolRun.Sample

/-! From a height gauge to the actual finite tests. When applying
the gauge, the variables outside the input range are assigned zero.
Agreement on the original coordinates is enough for all conclusions. -/
set_option autoImplicit false
namespace Rank2.Synth
open Pencil
variable {n p m a b : ℕ} {K : Type} [Field K] {full : Bool}

namespace FiniteHeight

def pad (n p m : ℕ) (x : ℕ → K) := entriesOf (table n p m x) 0

theorem pad_eq (x : ℕ → K) (i : ℕ) (hi : i < size n p m) :
    x i = pad n p m x i := by
  simp [pad,entriesOf,hi,lookup]

theorem pad_zero (x : ℕ → K) (i : ℕ) (hi : size n p m ≤ i) :
    pad n p m x i = 0 := by
  simp [pad,entriesOf,not_lt.mpr hi]

theorem regs_pad (n p m : ℕ) (x : ℕ → K) :
    dataRegs n p m (pad n p m x) = dataRegs n p m x :=
  funext fun i => (pad_eq x _ i.isLt).symm

theorem post_pad [DecidableEq K] (x : ℕ → K) (full : Bool) (u : Audit.Report n p m) :
    (post n p m full u).holds (pad n p m x) ↔ (post n p m full u).holds x := by
  rw [post_iff,post_iff,pad,recover]

end FiniteHeight
open FiniteHeight

theorem Compatible.approved {t : Candidate n p m} (ht : Compatible full t a) (hab : a ≤ b)
    (H : ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
      ∃ g : Gauge K, InputBound g 1 (table n p m x) ∧
        ∀ y : K, height g y ≤ b → Fraction x b y) : Approved full t b := by
  intro z K _ _ x hz
  cases z with
  | false =>
    have h₀ : InputBound none 1 (table n p m x) :=
      ⟨fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
    obtain ⟨hp,hw⟩ := ht K x none h₀
    exact forward_complete (h:=height none) (b:=a) (x:=x) (full:=full)
      (ok:=fun _ => .yes) (fun _ _ => Fml.holds_yes _) t (start _) hp hw
  | true =>
    have : CharZero K := hz rfl
    obtain ⟨g,hi,hg⟩ := H K (pad n p m x)
    obtain ⟨hp,hw⟩ := ht K _ g hi
    rw [regs_pad,post_pad] at hp
    rw [regs_pad] at hw
    exact forward_complete (h:=height g) (b:=b) (x:=x) (full:=full)
      (ok:=finiteProbe (size n p m) b)
      (fun _ hs => padded (pad_eq x) (pad_zero x) (hg _ hs)) t (start _) hp (hw.trans hab)

end Rank2.Synth
