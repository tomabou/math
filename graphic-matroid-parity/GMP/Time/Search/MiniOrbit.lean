import GMP.Time.Search.MiniRow

/-!
# Selecting the directed graph for a Join calendar
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Lamps := ℕ × ℕ

def ahead (u : Bool) (n : ℕ) (z : Entries Sample) :=
  andR (flipR u (relate edge n z)) (tr (relate orderLevel n z))

def live (u : Bool) (n : ℕ) (z : Entries Sample) (A B : Pred) :=
  frameR A B (ahead u n z)

def turn (e : Kit × Bool × Values3) : Run ℕ :=
  Cost.bind (flip (e.1,e.2.1,e.2.2.1)) fun r =>
  Cost.bind (reverse (e.1,e.2.2.2.2)) fun b => both (e.1,r,b)

def active (e : Kit × Bool × Values3 × Lamps) : Run ℕ :=
  Cost.bind (turn (e.1,e.2.1,e.2.2.1)) fun w =>
  restrictTo (e.1,e.2.2.2.1,e.2.2.2.2,w)

theorem turn_expr : Expr Bit turn := by certify_cost [flip_expr,reverse_expr,both_expr]
theorem active_expr : Expr Bit active := by certify_cost [turn_expr,restrictTo_expr]

theorem turn_cost (e : Kit × Bool × Values3) : (turn e).2 ≤ 21 := by
  simp only [turn,Cost.bind,reverse_cost,both_cost]
  have := flip_cost (e.1,e.2.1,e.2.2.1)
  omega

theorem active_cost (e : Kit × Bool × Values3 × Lamps) : (active e).2 ≤ 35 := by
  simp only [active,Cost.bind,restrictTo_cost]
  have := turn_cost (e.1,e.2.1,e.2.2.1)
  omega

structure Lights (k : ℕ) (A B : Pred) (p : Lamps) : Prop where
  high : Represents k p.1 (square A)
  low : Represents k p.2 (square B)

variable {k n : ℕ} {z : Entries Sample} {t : Kit} {a : Values3} {p : Lamps} {A B : Pred}

theorem Kit.Valid.turn (v : Kit.Valid k t) (r : Records k n z a) (u : Bool) :
    Represents k (Mini.turn (t,u,a)).1 (ahead u n z) :=
  v.both (v.flip r.edges u) (v.reverse r.levels)

theorem Kit.Valid.active (v : Kit.Valid k t) (r : Records k n z a)
    (l : Lights k A B p) (u : Bool) :
    Represents k (Mini.active (t,u,a,p)).1 (live u n z A B) :=
  v.restrictTo l.high l.low (v.turn r u)

def only (x : ℕ) : Pred := fun i => i = x

theorem Kit.Valid.only {x : ℕ} (v : Kit.Valid k t) (h : x < k) :
    Represents k (Mini.unit (t,x,x)).1 (square (Mini.only x)) := by
  apply (v.unit h h).congr
  intro i _ j _
  unfold dot square Mini.only
  omega

theorem Lights.dark (k : ℕ) : Lights k (fun _ => False) (fun _ => False) (0,0) :=
  ⟨(Represents.zero k).congr (by simp [square]),(Represents.zero k).congr (by simp [square])⟩

theorem live.keys {u : Bool} {R : Rel} (sub : ∀ i j, R i j → live u n z A B i j) :
    By k (relate orderKey n z) (key ∘ z) (row k R) ∧
    By k (relate orderKey n z) (key ∘ z) (col k R) := by
  constructor
  · apply byKey
    rintro i _ ⟨j,_,e⟩
    exact (sub i j e).2.2.2.2.1
  apply byKey
  rintro j _ ⟨i,_,e⟩
  exact (sub i j e).2.2.2.1

end GMP.Search.Mini

