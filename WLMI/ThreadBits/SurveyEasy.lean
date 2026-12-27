import WLMI.ThreadBits.Laws

/-! # Structural certificates for searches using only masked sums and their zero tests -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction)

def basic : Instruction → Bool
  | .nmul | .kadd | .ksub | .kmul | .kinv | .rtimes | .rinv => false
  | _ => true

def clean : Twin.Tree → Bool
  | .atom o => basic o
  | .seq a b | .pair a b => clean a && clean b
  | .table _ a | .alarm _ a => clean a
  | .branch a b c | .option a b c | .sum a b c | .unwind a b c =>
      clean a && clean b && clean c
  | .stream _ a b | .fold _ a b | .repeatUntil _ a b => clean a && clean b

variable {a b c p q : Twin.Tree} {n k l m : ℕ}

/-- The loop of one inner product. Its output is consumed immediately by a zero test. -/
def probe (n : ℕ) (a b : Twin.Tree) : Twin.Tree :=
  .fold n (.atom .kzero)
    (.seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst)))
      (.seq (.pair a b) (.atom .kmul)))
        (.seq (.atom .snd) (.atom .snd))) (.atom .kadd))

/-- The allowance counts additions and subtractions along any flow of field data.
Multiplications inside a probe cannot reach the output of the enclosing expression. -/
inductive Easy : Twin.Tree → ℕ → Prop
  | free {a : Twin.Tree} (h : clean a) : Easy a 0
  | add : Easy (.atom .kadd) 1
  | sub : Easy (.atom .ksub) 1
  | test {a b : Twin.Tree} {n : ℕ} (ha : clean a) (hb : clean b) :
      Easy (.seq (probe n a b) (.atom .test)) 0
  | prepared {p a b : Twin.Tree} {n : ℕ} (hp : clean p) (ha : clean a) (hb : clean b) :
      Easy (.seq (.seq p (probe n a b)) (.atom .test)) 0
  | seq {a b : Twin.Tree} {k l : ℕ} (ha : Easy a k) (hb : Easy b l) : Easy (.seq a b) (k+l)
  | pair {a b : Twin.Tree} {k l : ℕ} (ha : Easy a k) (hb : Easy b l) : Easy (.pair a b) (max k l)
  | branch {a b c : Twin.Tree} {k l m : ℕ} (ha : Easy a k) (hb : Easy b l) (hc : Easy c m) :
      Easy (.branch a b c) (max k (max l m))
  | option {a b c : Twin.Tree} {k l m : ℕ} (ha : Easy a k) (hb : Easy b l) (hc : Easy c m) :
      Easy (.option a b c) (k+max l m)
  | sum {a b c : Twin.Tree} {k l m : ℕ} (ha : Easy a k) (hb : Easy b l) (hc : Easy c m) :
      Easy (.sum a b c) (k+max l m)
  | table {a : Twin.Tree} {n k : ℕ} (ha : Easy a k) : Easy (.table n a) k
  | fold {a b : Twin.Tree} {n k l : ℕ} (ha : Easy a k) (hb : Easy b l) :
      Easy (.fold n a b) (k+n*l)
  | repeatUntil {a b : Twin.Tree} {n k l : ℕ} (ha : Easy a k) (hb : Easy b l) :
      Easy (.repeatUntil n a b) (k+n*l)
  | mono {a : Twin.Tree} {k l : ℕ} (ha : Easy a k) (h : k ≤ l) : Easy a l

theorem clean.seq (ha : clean a) (hb : clean b) : clean (.seq a b) := by
  rw [clean,ha,hb]; rfl

theorem clean.pair (ha : clean a) (hb : clean b) : clean (.pair a b) := by
  rw [clean,ha,hb]; rfl

theorem clean.option (ha : clean a) (hb : clean b) (hc : clean c) : clean (.option a b c) := by
  rw [clean,ha,hb,hc]; rfl

theorem clean.sum (ha : clean a) (hb : clean b) (hc : clean c) : clean (.sum a b c) := by
  rw [clean,ha,hb,hc]; rfl

theorem clean.branch (ha : clean a) (hb : clean b) (hc : clean c) : clean (.branch a b c) := by
  rw [clean,ha,hb,hc]; rfl

theorem clean.table (ha : clean a) : clean (.table n a) := ha

theorem clean.fold (ha : clean a) (hb : clean b) : clean (.fold n a b) := by
  rw [clean,ha,hb]; rfl

end WLMI.ThreadBits.Scanning
