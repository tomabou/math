import FastLDMI.Global.Load

/-! # A scalar trace for Euclidean parity and digit decoding -/

namespace FastLDMI.ParityAudit

/-- Only integer quotient by the fixed constant two is used. -/
inductive Event where
  | read | keep
  | cast (n : ℕ)
  | half (x : ℤ)
  | add (x y : ℤ)
  | sub (x y : ℤ)
  | eq (x y : ℤ)

structure Output (A : Type) where
  value : A
  log : List Event

def link {A B : Type} (p : Output A) (q : A → Output B) : Output B :=
  let r := q p.value
  ⟨r.value,p.log ++ [.keep] ++ r.log⟩

instance : Bind Output := ⟨link⟩

def castNat (n : ℕ) : Output ℤ := ⟨n,[.read,.keep,.cast n]⟩
def half (x : ℤ) : Output ℤ := ⟨x/2,[.read,.keep,.half x]⟩
def add (x y : ℤ) : Output ℤ := ⟨x+y,[.read,.read,.add x y]⟩
def sub (x y : ℤ) : Output ℤ := ⟨x-y,[.read,.read,.sub x y]⟩
def equal (x y : ℤ) : Output Bool := ⟨decide (x=y),[.read,.read,.eq x y]⟩

def parity (x : ℤ) := do
  let q ← half x
  let d ← add q q
  let r ← sub x d
  equal r 1

def odd (n : ℕ) := do
  let x ← castNat n
  parity x

def decode (l x : ℤ) := do
  let y ← half x
  let z ← half y
  add z l

def Matches {A : Type} (p : Output A) (q : Pulse A) :=
  p.value = q.val ∧ p.log.length = q.time

theorem parity_exact (x : ℤ) : Matches (parity x) (Pulse.parity x) ∧
    (parity x).log.length = 15 := ⟨⟨rfl,rfl⟩,rfl⟩

theorem odd_exact (n : ℕ) : Matches (odd n) (Pulse.odd n) ∧
    (odd n).log.length = 19 := ⟨⟨rfl,rfl⟩,rfl⟩

theorem decode_exact (l x : ℤ) : Matches (decode l x) (Global.decodeEntry l x) ∧
    (decode l x).log.length = 11 := ⟨⟨rfl,rfl⟩,rfl⟩

/-- The quotient is rounded towards negative infinity. The equality and
the bit determine a unique Euclidean decomposition for every signed price. -/
theorem quotient (x : ℤ) :
    let q := (half x).value
    (q.natAbs ≤ x.natAbs) ∧
    (∀ z : ℤ, q = z ↔ 2*z ≤ x ∧ x < 2*z+2) ∧
    (∀ z : ℤ, ∀ b : Bool, x = 2*z + (if b then 1 else 0) ↔
      q = z ∧ (parity x).value = b) := by
  change (x/2).natAbs ≤ x.natAbs ∧ (∀ z : ℤ, x/2 = z ↔ 2*z ≤ x ∧ x < 2*z+2) ∧
    (∀ z : ℤ, ∀ b : Bool, x = 2*z + (if b then 1 else 0) ↔
      x/2 = z ∧ decide (x-(x/2+x/2) = 1) = b)
  refine ⟨by omega, fun z => by omega, ?_⟩
  intro z b
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega

theorem negative_odd (k : ℕ) :
    (half (-2*(k:ℤ)-1)).value = -(k:ℤ)-1 ∧ (Pulse.parity (-2*(k:ℤ)-1)).val = true := by
  rw [← (parity_exact _).1.1,← (quotient _).2.2 _ true]
  simp only [if_true]
  omega

theorem odd_value (n : ℕ) : (odd n).value = decide (n % 2 = 1) :=
  (odd_exact n).1.1.trans (Pulse.odd_val n)

end FastLDMI.ParityAudit
