import FastLDMI.Numeric.Dynamic.Flips

/-!
# Local physical clock inequalities

All bounds refer to the elapsed time on a particular execution of a
primitive physical request. They require neither progress nor a bound
on the number of invocations. The observation charge uses only changes
in the mark array across the request. The reserve is an accounting term,
never read by the code and never added to the elapsed clock.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic

open Scaling Machine Dispatch

def seek (M u : ℕ) (z : Zone) :=
  if z.marked then M else M * (1+u)

def breadth (M u : ℕ) (z : Zone) (δ : ℕ) :=
  if z.high then M else
    match z.cap with
    | some L => M * root L
    | none => M * (root δ + u)

theorem breadth_least (M u : ℕ) (z : Zone) (δ : ℕ) :
    M ≤ breadth M u z δ := by
  unfold breadth
  split
  · exact le_rfl
  cases z.cap with
  | none =>
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left M (show 1 ≤ root δ + u by unfold root; omega)
  | some L =>
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (root_pos L)

theorem breadth_medium {z : Zone} {L : ℕ} (low : z.high = false) (cap : z.cap = some L)
    (M u δ : ℕ) : breadth M u z δ = M * root L := by simp [breadth,low,cap]

theorem breadth_small {z : Zone} (low : z.high = false) (cap : z.cap = none)
    (M u δ : ℕ) : breadth M u z δ = M * (root δ + u) := by simp [breadth,low,cap]

theorem seek_le {z : Zone} (low : z.high = false) (M u δ : ℕ) :
    seek M u z ≤ breadth M u z δ := by
  cases e : z.cap with
  | some L =>
    simpa [seek,Zone.marked,e] using breadth_least M u z δ
  | none =>
    simp only [seek,Zone.marked,e,Option.isSome_none, Bool.false_eq_true,if_false,
      breadth_small low e]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (root_pos _) _)

theorem below_eq {z : Zone} (low : z.high = false) (M u : ℕ) (e : Event) :
    stageWeight M u z e = breadth M u z e.width + e.bill.up + e.bill.down := by
  cases cap : z.cap <;> simp [stageWeight,low,below,breadth,cap]

variable {t m : ℕ} {X I K : Type}

/-- Clean states have no pending exchange. The optional extra predicate
for a medium width trial permits a guarantee of sufficient margin at
the top of the physical forest. -/
structure Cache (t m : ℕ) (X : Type) where
  clear : Node t m X → Prop
  active : Zone → Node t m X → Prop
  prepared : Zone → Node t m X → Prop
  /-- The size bound needed for a Rule 3 recovery at the selected components. -/
  picked : Node t m X → Mask m → Prop
  reserve : Zone → Node t m X → ℕ
  height : Node t m X → ℕ

/-- Measured in units of M times the cumulative large-node length.
A common movement in the upper range has width one. Once that range
is left the tracked height may be zero. -/
def rise (M : ℕ) (z : Zone) := if z.high then 2*M else 0

def expense (M : ℕ) (z : Zone) (r : Route m) := if r = .again then rise M z else 0

def Cache.ready (C : Cache t m X) (z : Zone) (x : Node t m X) :=
  C.active z x ∧ (z.high = false → z.marked = true → C.prepared z x)

variable [Fintype I] [DecidableEq I] [Field K]

/-- One cost unit is normally a factor times n*M. The last two groups
describe the actual calls within and outside the observation period. -/
structure Rules (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (C : Cache t m X) (u fee : ℕ) : Prop where
  reset : ∀ {x v p}, E.Normal x A b → C.clear x → C.height x ≤ E.peak → 0 < (E.live x).card →
    E.call x .reset v p →
    C.active (E.window x).zone ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧
      p + C.reserve (E.window x).zone ⟨x.tree,v⟩ ≤ fee*E.n
  watch : ∀ {x v p z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = true →
    (∀ i, ((E.face x).marks i).seen = none) → E.call x .watch v p →
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*E.n
  release : ∀ {x v p z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → E.call x .release v p →
    C.clear ⟨x.tree,v⟩ ∧ (∀ P, C.picked x P → C.picked ⟨x.tree,v⟩ P) ∧
      C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ C.reserve z x + fee*E.n
  batch : ∀ {x v p z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = true →
    Chart.Seen (E.face x).marks (E.face x).origin → E.call x .batch v p →
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ ∃ r,
      Face.Marked E.data (E.face x) start (E.views.face v) r ∧
      p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*upper E.data.M r
  consume : ∀ {x v p z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = false →
    E.call x (.consume z.marked) v p →
    C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*(seek E.data.M u z + changed (E.face x).marks (E.views.face v).marks)
  sizes : ∀ {x v p z}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → 0 < (E.live x).card →
    (E.face x).chart.stopped → E.call x .sizes v p →
    (∀ P, x.tree.Selection (E.live ⟨x.tree,v⟩) E.data.M (E.views.size v) .individual P →
      C.picked ⟨x.tree,v⟩ P) ∧ C.active z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x + fee*E.data.M
  prepare : ∀ {x v p z L}, E.Normal x A b → C.active z x → C.height x ≤ E.peak → z.high = false →
    z.cap = some L → 0 < L → (E.face x).chart.stopped → E.call x (.prepare L) v p →
    C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*(E.data.M * root L + changed (E.face x).marks (E.views.face v).marks)
  ask : ∀ {x v p z P}, E.Good x A b → C.ready z x → C.height x ≤ E.peak → z.high = false →
    Query E.data x.tree (E.face x) P false z.cap →
    E.call x (Engine.askCommand x P false z.cap) v p →
    C.ready z ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ ∀ i ∈ P, p + C.reserve z ⟨x.tree,v⟩ ≤ C.reserve z x +
      fee*breadth E.data.M u z (E.views.answer v i)
  raise : ∀ {x v p z P d}, E.Good x A b → C.ready z x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P false z.cap →
    x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) d →
    E.call x (Engine.upCommand x P false d) v p →
    C.active z ⟨x.tree.shorten d,v⟩ ∧
      C.height ⟨x.tree.shorten d,v⟩ ≤ C.height x + rise E.data.M z ∧ ∀ i ∈ P,
      p + C.reserve z ⟨x.tree.shorten d,v⟩ ≤ C.reserve z x + fee*breadth E.data.M u z (d i)
  align : ∀ {x v p z}, E.Good x A b → C.active z x → C.height x ≤ E.peak + 2*E.data.M →
    E.call x (.align (E.normalize x).out) v p →
    C.active z ⟨(E.normalize x).out,v⟩ ∧ C.height ⟨(E.normalize x).out,v⟩ ≤ C.height x ∧
      p + C.reserve z ⟨(E.normalize x).out,v⟩ ≤ C.reserve z x + fee*E.data.M
  individual : ∀ {x v p P}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P true none → C.picked x P →
    E.call x (Engine.askCommand x P true none) v p →
    C.picked ⟨x.tree,v⟩ P ∧ C.clear ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  advance : ∀ {x v p P d}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    Query E.data x.tree (E.face x) P true none → C.picked x P →
    x.tree.Width (E.face x).chart P true (x.tree.limit none (List.finRange m)) d →
    E.call x (Engine.upCommand x P true d) v p →
    C.clear ⟨x.tree.shorten d,v⟩ ∧ C.height ⟨x.tree.shorten d,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  maximum : ∀ {x v p}, E.Good x A b → C.clear x → C.height x ≤ E.peak → E.call x .maximum v p →
    C.clear ⟨x.tree,v⟩ ∧ C.height ⟨x.tree,v⟩ ≤ C.height x ∧ p ≤ fee*E.n
  normalize : ∀ {x v p}, E.Good x A b → C.clear x → C.height x ≤ E.peak →
    E.call x (.align (E.normalize x).out) v p →
    C.clear ⟨(E.normalize x).out,v⟩ ∧ C.height ⟨(E.normalize x).out,v⟩ ≤ C.height x ∧ p ≤ fee*E.n

end FastLDMI.Numeric.Dynamic
