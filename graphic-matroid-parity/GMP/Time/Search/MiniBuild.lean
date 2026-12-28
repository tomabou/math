import GMP.Time.Search.MiniDigit

/-!
# A checked compiler from a cell predicate to an address
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

variable {X : Type}

abbrev Cursor (X : Type) := (X × ℕ) × Lane

def advance (task : X × ℕ → Run Bool) (w : ℕ × Cursor X) : Run (Cursor X) :=
  Cost.bind (task (w.2.1.1,w.1)) fun b =>
  Cost.bind (tick (w.2.2,w.1,b)) fun y =>
  ret (w.2.1,y)

def scan (task : X × ℕ → Run Bool) (z : X × ℕ) : Run Lane :=
  Cost.bind (ret (z,((1,0,0) : Lane))) fun a =>
  Cost.bind (Cost.loop a.1.2 (fun i x => advance task (i,x)) a) fun y => ret y.2

theorem lane_scalar : Scalar Bit Lane := .pair .index (.pair .index .index)

variable (task : X × ℕ → Run Bool)

theorem advance_checked (sx : Scalar Bit X) (check : Checked Bit task) :
    Checked Bit (advance task) := by
  unfold advance
  apply Checked.invoke (a:=fun w : ℕ × Cursor X => (w.2.1.1,w.1))
    (q:=fun (u : (ℕ × Cursor X) × Bool) =>
      Cost.bind (tick (u.1.2.2,u.1.1,u.2)) fun y => ret (u.1.2.1,y))
    (.pair sx .index) (by certify_cost) check
  certify_cost [tick_expr]

theorem scan_checked (sx : Scalar Bit X) (check : Checked Bit task) :
    Checked Bit (scan task) := by
  unfold scan
  certify_cost [advance_checked task sx check]

structure Content (P : ℕ → Prop) (n : ℕ) (z : Lane) : Prop where
  factor : z.1 = 2^n
  valid : z.2.1 < 2^n
  bit : ∀ i < n, z.2.1.testBit i = true ↔ P i
  empty : z.2.2 = 0 → ∀ i < n, ¬P i
  chosen : z.2.2 ≠ 0 → z.2.2-1 < n ∧ P (z.2.2-1)

variable {P : ℕ → Prop} {n : ℕ} {z : Lane}

theorem Content.zero (P : ℕ → Prop) : Content P 0 (1,0,0) :=
  ⟨rfl,by decide,by simp,by simp,by simp⟩

theorem Content.succ (v : Content P n z) (b : Bool) (val : b = true ↔ P n) :
    Content P (n+1) (tick (z,n,b)).1 ∧ (tick (z,n,b)).2 ≤ 7 := by
  obtain ⟨factor,valid,look,out,pick⟩ := v
  rcases z with ⟨t,c,w⟩
  dsimp only at *
  subst t
  cases b with
  | true =>
    rw [tick_on]
    have hi : 2^n+c < 2^(n+1) := by rw [pow_succ]; omega
    refine ⟨⟨pow_succ _ _ |>.symm,hi,?_,?_,?_⟩,le_rfl⟩
    · intro i hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with lt|rfl
      · rw [keep_lower valid lt]; exact look _ lt
      have on := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_add_right _ _) hi
      rw [on]
      exact val
    · simp
    simp [val.mp rfl]
  | false =>
    rw [tick_off]
    have hi : c < 2^(n+1) := by rw [pow_succ]; omega
    refine ⟨⟨pow_succ _ _ |>.symm,hi,?_,?_,?_⟩,show 3 ≤ 7 by decide⟩
    · intro i hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with lt|rfl
      · exact look _ lt
      rw [Nat.testBit_lt_two_pow valid]
      exact val
    · intro eq i hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with lt|rfl
      · exact out eq _ lt
      exact fun h => Bool.false_ne_true (val.mpr h)
    intro nz
    exact ⟨Nat.lt_succ_of_lt (pick nz).1,(pick nz).2⟩

end GMP.Search.Mini

