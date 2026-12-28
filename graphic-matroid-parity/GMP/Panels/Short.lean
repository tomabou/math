import GMP.Panels.Pass

/-!
# Short batches and auxiliary checks

An auxiliary edge returned in a physical search may fail the actual
contact test. Instead of descending on a zero, a check for one live
row or for two independent rows is started one level lower. A further
false hit can replace that check. The most recently started check is
the only one that can lead to a repair before the next restart.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Stack UMP.Root

/-- Lower depth, suspect row, the columns of the cut and a selector. -/
abbrev Issue := ℕ × ℕ × ℕ × ℕ × ℕ

def none : Issue := (0,0,0,0,0)

abbrev Crossing := Reply × Bool × Bool

structure Tools (S : Type) where
  cross : Routine Bit (S × Request) (S × Crossing)
  repair : Routine Bit (S × Issue) S
  kind : Routine Bit (S × Keys) (S × ℕ × ℕ)

/-- In addition to ordinary signals, 5 requests a one-row liveness
descent and 6 a two-row independence descent to justify a repair. -/
abbrev Alert := Signal × Issue
abbrev Inspect (S : Type) := Routine Bit (S × Keys) (S × Alert)

variable {n : ℕ} {B : Board (Fin n)} {u : Front (Fin n)} {i j a b : Fin n}

/-- A nonvanishing single descent. -/
inductive Vital (B : Board (Fin n)) : Fin n → Prop where
  | leaf {i : Fin n} (zero : B.level i = 0) (active : B.source i = true) : Vital B i
  | up {i a : Fin n} (contact : B.A i a ≠ 0) (tail : Vital B a) : Vital B i

theorem Vital.of_route {xs : Traces n} (h : B.Route i j xs) : Vital B i ∧ Vital B j := by
  induction h with
  | leaf l r hi hj => exact ⟨.leaf l hi,.leaf r hj⟩
  | @up i j a b xs g _ lower =>
    constructor
    · by_cases u : B.A i a = 0
      · exact .up (fun e => g (by rw [u,e,zero_mul,zero_mul])) lower.2
      · exact .up u lower.1
    · by_cases u : B.A j a = 0
      · exact .up (fun e => g (by rw [u,e,mul_zero,mul_zero])) lower.2
      · exact .up u lower.1

/-- Only ordinary rows can be used to justify a repair. The root
relation is allowed to include these supplemental comparisons. -/
structure Guide (B : Board (Fin n)) where
  ordinary : Fin n → Prop
  follows : ∀ i, ordinary i → ∀ a, B.A i a ≠ 0 → ordinary a
  paired : ∀ i j, ordinary i → ordinary j → B.level i = B.level j → B.root i j
  justified : Issue → Prop

variable (L : Guide B)

/-- A unary inquiry always uses equal keys. All true pair inquiries
have distinct keys because their known colors differ. -/
inductive Ready (u : Front (Fin n)) (i j : Fin n) : Prop where
  | pair (reach : B.Reach i j) (req : u.Request i j)
  | one (eq : i = j) (ord : L.ordinary i) (keep : u.keep i = true)

/-- Logical content of a signal at a fixed numerical state. -/
inductive Plan (u : Front (Fin n)) (i j : Fin n) : Alert → Prop where
  | left {z : Alert} (tag : z.1.1 = 0) (empty : u.Empty (B.A i)) : Plan u i j z
  | right {z : Alert} (tag : z.1.1 = 1) (empty : u.Empty (B.A j)) : Plan u i j z
  | join {z : Alert} (tag : z.1.1 = 2 ∨ z.1.1 = 3)
      (diff : i ≠ j) (cert : Certified B.A u (u.join i j)) : Plan u i j z
  | descend {a b : Fin n} {z : Alert} (code : z.1 = (4,a.val,b.val))
      (req : u.Request a b) (minor : Cross (B.A i) (B.A j) a b) : Plan u i j z
  | single {a : Fin n} {z : Alert} (code : z.1 = (4,a.val,a.val))
      (same : i = j) (keep : u.keep a = true) (contact : B.A i a ≠ 0) : Plan u i j z
  | live {a : Fin n} {z : Alert} (code : z.1 = (5,a.val,a.val))
      (lower : B.level i = B.level a + 1) (ord : L.ordinary a) (keep : u.keep a = true)
      (use : Vital B a → L.justified z.2) : Plan u i j z
  | independent {a b : Fin n} {z : Alert} (code : z.1 = (6,a.val,b.val))
      (lower : B.level i = B.level a + 1) (eq : B.level a = B.level b)
      (oa : L.ordinary a) (ob : L.ordinary b) (req : u.Request a b)
      (use : B.Possible a b → L.justified z.2) : Plan u i j z

end GMP.Panels.Short
