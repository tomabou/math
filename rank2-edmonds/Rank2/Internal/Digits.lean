import Rank2.Internal.Triangle
import Mathlib.Data.Nat.Bitwise

/-! Reduce label disagreements on wedges to two Boolean products
per digit. Each digit array is tabulated with all its entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.BoolMM
open Code Run Cut Frag

def digits (n : ℕ) := Nat.log 2 n + 1
abbrev Digit (n : ℕ) := Fin (digits n) × Bool
abbrev Labels (m n : ℕ) := Table (Fin m) (Table (Fin m) (Addr (Fin n)))
abbrev Layer (m n : ℕ) := Both (Edges m) (Labels m n)
abbrev Tagged (m n : ℕ) := Both (Three m) (Both (Labels m n) (Labels m n))
abbrev Lab (m n : ℕ) := Fin m → Fin m → Fin n

variable {m n w h W H : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire} {x : A K}
    {g : Gauge K} {E F G : Relation m} {q : Product m} {T U : Test m} {a b : Lab m n}

def side (a : Lab m n) (E : Relation m) (s : Digit n) (i j : Fin m) :=
  E i j ∧ (a i j).val.testBit s.1.val = s.2

def other (s : Digit n) : Digit n := (s.1,!s.2)

def different (E F G : Relation m) (a b : Lab m n) (i t j : Fin m) :=
  targets E F G i t j ∧ a i t ≠ b t j

def matchAt (E F G : Relation m) (a b : Lab m n) (s : Digit n) : Test m :=
  targets (side a E s) (side b F (other s)) G

theorem diff_iff (i t j : Fin m) :
    different E F G a b i t j ↔ ∃ s, matchAt E F G a b s i t j := by
  constructor
  · rintro ⟨⟨he,hf,hg⟩,h⟩
    have hv : ∃ k, (a i t).val.testBit k ≠ (b t j).val.testBit k := by
      by_contra! h'
      exact h (Fin.ext (Nat.eq_of_testBit_eq h'))
    obtain ⟨k,hk⟩ := hv
    have hd : k < digits n := by
      by_contra! hy
      have hn : n < 2^k := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
        (Nat.pow_le_pow_right (by decide) hy)
      exact hk ((Nat.testBit_eq_false_of_lt ((a i t).isLt.trans hn)).trans
        (Nat.testBit_eq_false_of_lt ((b t j).isLt.trans hn)).symm)
    exact ⟨(⟨k,hd⟩,_),⟨he,rfl⟩,⟨hf,Bool.eq_not_iff.mpr hk.symm⟩,hg⟩
  · rintro ⟨s,⟨he,ha⟩,⟨hf,hb⟩,hg⟩
    refine ⟨⟨he,hf,hg⟩,fun h => ?_⟩
    rw [h] at ha
    exact (Bool.eq_not_iff.mp hb) ha

def digit (s : Digit n) : Code A (Mask n) :=
  .tab fun i => .flag (decide (i.val.testBit s.1.val = s.2))

def bitLine (a : Digit n) (i : Fin n) := decide (i.val.testBit a.1.val = a.2)

theorem digit_ok (g : Gauge K) (x : A K) (s : Digit n) :
    Cost g (digit s) x (bitLine s) (n*3) 0 := by
  have hh := Cost.table (I := Fin n) (B := Flag) (v := bitLine s)
    (fun i => Cost.flag g x (bitLine s i))
  rw [Fintype.card_fin] at hh
  exact hh

def filtered (m : ℕ) (s : Digit n) : Code (Layer m n) (Edges m) :=
  .keep (digit s) (.tab fun i => .tab fun j =>
    both (.atIdx (.atIdx (.seq .fst .fst) i) j)
      (.read .snd (.atIdx (.atIdx (.seq .fst .snd) i) j)))

def filterW (m n : ℕ) := n*3 + m*(m*13+2)

theorem filtered_ok (g : Gauge K) (s : Digit n) (a : Lab m n) (E : Relation m) :
    Cost g (filtered m s) (Scc.bits E,a) (Scc.bits (side a E s)) (filterW m n) 0 := by
  have hd := digit_ok (A := Layer m n) g (Scc.bits E,a) s
  have hp := Peek.fst (A := Layer m n) (B := Mask n) g (Scc.bits E,a) (bitLine s)
  have he := hp.left.cost (small _ E)
  have ha := hp.right.cost (h := 0) (fun _ _ => trivial)
  have ht := Cost.snd (A := Layer m n) (B := Mask n) (x := (Scc.bits E,a))
    (g := g) (y := bitLine s) (h := 0) (fun _ => trivial)
  exact hd.keep (edges (E := side a E s) (fun i j => (entry he i j).both
    (Tests.make (ht.read ((ha.get i).get j)) decide_eq_true_iff)))

end Rank2.Internal.BoolMM
