import FastLDMI.Audit.Sites.KeyBundle

/-! Typed conditional jumps with statically composed targets, using the Dag scalar instructions. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

/-- Fixed jump destinations. Each instruction falls through to or jumps
to its next instruction. No intermediate Boolean or closure is stored. -/
abbrev Target := Unit → Measured Bool
abbrev Guard := Target → Target → Measured Bool

def fits (g : Guard) (v : Bool) (n : ℕ) : Prop :=
  ∀ y z, let a := (if v then y else z) ()
         (g y z).result = a.result ∧ (g y z).time ≤ n + a.time

def pre (p : List Scalar) (x : Measured Bool) : Measured Bool :=
  ⟨x.result,steps p + x.time⟩

def check (p : List Scalar) (v : Bool) : Guard :=
  fun y z => pre p ((if v then y else z) ())

theorem check_fits (p : List Scalar) (v : Bool) : fits (check p v) v (steps p) :=
  fun _ _ => ⟨rfl,le_rfl⟩

def both (a b : Guard) : Guard := fun y z => a (fun _ => b y z) z
def invert (a : Guard) : Guard := fun y z => a z y

variable {a b : Guard} {v w : Bool} {m n : ℕ}

theorem both_fits (h : fits a v n) (k : fits b w m) :
    fits (both a b) (v && w) (n+m) := by
  intro y z
  have e := h (fun _ => b y z) z
  have f := k y z
  cases v <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,
    ↓reduceIte, both] at e ⊢
  · exact ⟨e.1,by have := e.2; omega⟩
  · exact ⟨e.1.trans f.1,by have := e.2; have := f.2; omega⟩

theorem invert_fits (h : fits a v n) : fits (invert a) (!v) n := by
  intro y z
  cases v <;> exact h z y

/-- The sparse length and the stamp and inverse array handles are live
while the child list is being scanned. On a hit or miss the respective
comparison jumps directly to the matching destination. -/
def probe (M : Mask V) (i : V) : Guard :=
  match M with
  | .dense cells => check [.read,.jump] (cells i)
  | .keyed e => fun y z =>
    let j := e.table.stamp i
    if j < e.len then
      check [.read,.jump,.read,.jump] (decide (e.table.back j = some i)) y z
    else pre [.read,.jump] (z ())

theorem probe_fits (M : Mask V) (i : V) : fits (probe M i) (M.ask i).result 4 := by
  intro y z
  cases M with
  | dense cells =>
    exact ⟨rfl,Nat.add_le_add_right (show 2 ≤ 4 by decide) _⟩
  | keyed e =>
    simp only [probe,Mask.ask,quick]
    split
    · exact ⟨rfl,le_rfl⟩
    · exact ⟨rfl,Nat.add_le_add_right (show 2 ≤ 4 by decide) _⟩

theorem ask_four (M : Mask V) (i : V) : (M.ask i).time = 4 := by
  cases M with
  | dense => rfl
  | keyed => simp only [Mask.ask,quick]; split <;> rfl

end FastLDMI.BranchCosts
