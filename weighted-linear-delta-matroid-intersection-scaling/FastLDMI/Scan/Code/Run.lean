import FastLDMI.Scan.Code.Ast

/-!
# Interpreter and sound upper bounds

Each loop visit pays the body plus a loop test, one index operation,
a read of the current index and a write of the result or accumulator.
-/
open LDMI
namespace FastLDMI.Scan.Machine.Code
variable {V K A B C : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m : ℕ} {f : A → B}

def visits (cost : V → ℕ) : List V → ℕ
  | [] => 0
  | i :: is => cost i + 4 + visits cost is

def rounds (next : B → V → B) (cost : B → V → ℕ) (y : B) : List V → ℕ
  | [] => 0
  | i :: is => cost y i + 4 + rounds next cost (next y i) is

def time {A B n} {f : A → B} (p : Code d K n f) (x : A) : ℕ :=
  match p with
  | .atom a => a.time
  | .pair a b => a.time x + b.time x + 2
  | .seq (f := g) a b => a.time x + b.time (g x) + 1
  | .bind (f := g) a b => a.time x + b.time (x,g x) + 3
  | .branch (p := c) t a b => t.time x + 1 + if c x then a.time x else b.time x
  | .option (p := c) t a b => t.time x + 3 + match c x with
    | none => a.time x
    | some y => b.time (x,y)
  | .tab a => 4 + visits (fun i => a.time (x,i)) d.indices
  | .fold (f := g) (g := h) a b =>
    a.time x + 4 + rounds (fun y i => h ((x,i),y)) (fun y i => b.time ((x,i),y)) (g x) d.indices
  | .record a b c e f g h k => a.time x + b.time x + c.time x + e.time x +
      f.time x + g.time x + h.time x + k.time x + 8
  | .cap a _ => a.time x

def run (p : Code d K n f) (x : A) (y : B) (t : ℕ) := y = f x ∧ t = p.time x

omit [DecidableEq V] in
theorem visits_le {cost : V → ℕ} (L : List V) (h : ∀ i, cost i ≤ n) :
    visits cost L ≤ L.length * (n+4) := by
  induction L with
  | nil => simp [visits]
  | cons i L ih =>
    rw [visits,List.length_cons,Nat.succ_mul,add_comm (L.length * (n+4))]
    exact Nat.add_le_add (Nat.add_le_add_right (h _) _) ih

omit [DecidableEq V] in
theorem rounds_le (next : B → V → B) {cost : B → V → ℕ} (y : B) (L : List V)
    (h : ∀ x i, cost x i ≤ n) : rounds next cost y L ≤ L.length * (n+4) := by
  induction L generalizing y with
  | nil => simp [rounds]
  | cons i L ih =>
    rw [rounds,List.length_cons,Nat.succ_mul,add_comm (L.length * (n+4))]
    exact Nat.add_le_add (Nat.add_le_add_right (h _ _) _) (ih _)

theorem bounded (p : Code d K n f) (x : A) : p.time x ≤ n := by
  induction p with
  | atom => exact le_rfl
  | pair _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | seq _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | bind _ _ h k =>
    rw [time]; exact Nat.add_le_add_right (Nat.add_le_add (h _) (k _)) _
  | branch _ _ _ h k l =>
    rw [time]; split <;> have := h x <;> have := k x <;> have := l x <;> omega
  | option _ _ _ h k l =>
    rw [time]
    have u := h x
    have v := k x
    split
    · omega
    · rename_i y _; have := l (x,y); omega
  | tab _ h =>
    rw [time,Axis.len]
    exact Nat.add_le_add_left (visits_le _ (fun i => h (x,i))) _
  | fold _ _ h k =>
    rw [time,Axis.len]
    exact Nat.add_le_add (Nat.add_le_add_right (h x) _) (rounds_le _ _ _ (fun y i => k ((x,i),y)))
  | record _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    rw [time]
    have := h₁ x; have := h₂ x; have := h₃ x; have := h₄ x
    have := h₅ x; have := h₆ x; have := h₇ x; have := h₈ x
    omega
  | cap _ b h => rw [time]; exact (h _).trans b

def asFunction {g : A → B} (p : Code d K n f) (h : ∀ x, f x = g x) : Code d K n g :=
  (funext h : f = g) ▸ p

theorem unique (p : Code d K n f) (x : A) :
    ∃! w : B × ℕ, p.run x w.1 w.2 ∧ w.2 ≤ n := by
  refine ⟨(f x,p.time x),⟨⟨rfl,rfl⟩,p.bounded x⟩,fun w h => ?_⟩
  exact Prod.ext h.1.1 h.1.2

end FastLDMI.Scan.Machine.Code
