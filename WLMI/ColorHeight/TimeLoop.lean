import WLMI.ColorHeight.TimeBase
import WLMI.Delay.SpinePhase
import WLMI.Delay.SparsePhase

/-! # A per-iteration clock with a growing list bound

A search may reach the end of its iteration budget without a correct
answer. Even on such executions the pending list can grow by at most one
per pass, so every unwind has a uniform bound.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open Model Layer Sparse
variable {K X Y Z U : Type} [Field K] [DecidableEq K] {a b t i j r n l h : ℕ}

def mass : Mode r n → ℕ
  | none => 0
  | some u => u.2.length

def load : Ticket r n → ℕ
  | .inl none => 0
  | .inl (some u) => mass u
  | .inr (.inl u) => u.2.length
  | .inr (.inr (.inl u)) => u.2.2.length
  | .inr (.inr (.inr s)) => s.length

theorem resume (s : Stack r n) : mass (resumeAt s) ≤ s.length := by
  cases s <;> simp [mass,resumeAt]

theorem ticket_load (L : ℕ) (g : Sparse.Info r n)
    (A : Fin r → Option (Fin n)) (B : Fin n → Option (Fin r)) (x : Mode r n) :
    load (ticket L g A B x) ≤ mass x + 1 := by
  cases x with
  | none =>
    rw [ticket,startTicket]
    generalize _root_.WLMI.Layer.first _ _ = v
    cases v <;> simp [load,mass]
  | some u =>
    rw [ticket]
    split
    · simp [load,mass]
    · rename_i e _
      cases B e with
      | none => simp [testTicket,load,mass]
      | some j =>
        rw [testTicket,hitTicket]
        split <;> simp [load,mass]

theorem spine_load (J : Spine.Kit K n h) (L : ℕ) (p q : Wt (n+n))
    (v : Spine.Cache J r l) (x : Mode n (n+n)) :
    load (Spine.decideMove J L p q v x) ≤ mass x + 1 := by
  cases x with
  | none =>
    rw [Spine.decideMove]
    generalize Spine.first J.race v.2.2.1 = k
    cases k <;> simp [load,mass]
  | some u =>
    rw [Spine.decideMove]
    split
    · simp [load,mass]
    · rw [Spine.test]
      split
      · simp [load,mass]
      · rw [Spine.hit]
        split <;> simp [load,mass]

theorem unwind_bound (f : U → List U → Y → Y × ℕ)
    (h : ∀ i is y, (f i is y).2 ≤ a) (s : List U) (y : Y) :
    (unwindRun f s y).2 ≤ 1 + s.length*(a+3) := by
  induction s generalizing y with
  | nil => simp [unwindRun]
  | cons i is ih =>
    rw [unwindRun,List.length_cons,Nat.succ_mul]
    simp only [addCost]
    have := h i is y
    have := ih (f i is y).1
    omega

def Again (I : Y → Prop) : Y ⊕ Z → Prop
  | .inl y => I y
  | .inr _ => True

theorem loop_bound (f : Y → (Y ⊕ Z) × ℕ) (I : ℕ → Y → Prop)
    (h : ∀ i, i < n → ∀ y, I i y → (f y).2 ≤ a ∧ Again (I (i+1)) (f y).1)
    (i j : ℕ) (y : Y) (hi : i+j ≤ n) (hy : I i y) :
    (loopRun f j y).2 ≤ 1+j*(a+3) := by
  induction j generalizing i y with
  | zero => simp [loopRun]
  | succ j ih =>
    have ⟨ht,hv⟩ := h i (by omega) y hy
    rw [loopRun,Nat.succ_mul]
    simp only [addCost]
    cases e : (f y).1 with
    | inl u =>
      rw [e] at hv
      have := ih (i+1) u (by omega) hv
      simp only
      omega
    | inr => simp only; omega

theorem Ticks.loopI {p : Cmd K X Y} {q : Cmd K (X × Y) (Y ⊕ Z)}
    (I : ℕ → Y → Prop)
    (hp : Ticks p a) (h₀ : ∀ x, I 0 (p.run x).1)
    (hq : ∀ x i, i < n → ∀ y, I i y →
      (q.run (x,y)).2 ≤ b ∧ Again (I (i+1)) (q.run (x,y)).1) :
    Ticks (.repeatUntil n p q) (a+1+(1+n*(b+3))) := by
  intro x
  simp only [Cmd.run,addCost]
  exact Nat.add_le_add (Nat.add_le_add_right (hp x) _)
    (loop_bound (fun y => q.run (x,y)) I (hq x) 0 n _ (by simp) (h₀ x))

end WLMI.ThreadBits.Digits
