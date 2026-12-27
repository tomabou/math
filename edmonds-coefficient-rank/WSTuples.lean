import WSScore
import Model
import ModelPoly

/-!
# Nested loops on tuples

The tuple length is a parameter of a fixed observation. Each of its
coordinates is provided by a projection in a nested loop. The order test
uses scalar index comparisons for all pairs of positions.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
open scoped Classical

variable {F X : Type} [Field F] [Height F] {P : X → Prop} {k n b r : ℕ}

/-- Cost of checking a fixed list of scalar propositions. -/
def allCost (k b : ℕ) := k * (b+2) + 1

def certAllList [Carrier F X] {α : Type} (p : X → α → Prop)
    (h : ∀ i, Cert F P (fun x => decide (p x i)) b) (l : List α) :
    Cert F P (fun x => decide (∀ i ∈ l, p x i)) (allCost l.length b) := by
  induction l with
  | nil =>
    exact ((Cert.bool true).weaken (by simp [allCost])).congr (by intro x _; simp)
  | cons i l ih =>
    let c := (h i).branch (ih.restrict fun _ hx => hx.1) (Cert.bool false)
    exact (c.weaken (by simp only [allCost,List.length_cons,Nat.succ_mul]; omega)).congr
      (by intro x _; by_cases e : p x i <;> simp [e])

def certAll [Carrier F X] (p : X → Fin k → Prop)
    (h : ∀ i, Cert F P (fun x => decide (p x i)) b) :
    Cert F P (fun x => decide (∀ i, p x i)) (allCost k b) := by
  exact ((certAllList p h (List.finRange k)).weaken (by simp)).congr (by intro x _; simp)

def strictCost (k r : ℕ) := allCost k (allCost k (r+1+(r+1)+1))

def certStrict [Carrier F X] {f : X → Fin k → Fin n}
    (hf : ∀ i, Cert F P (fun x => f x i) r) :
    Cert F P (fun x => decide (StrictMono (f x))) (strictCost k r) := by
  let Q (x : X) (i j : Fin k) := i < j → f x i < f x j
  have pair (i j : Fin k) : Cert F P (fun x => decide (Q x i j)) (r+1+(r+1)+1) := by
    by_cases h : i < j
    · exact ((hf i).val.lt (hf j).val).congr
        (by intro x _; apply decide_eq_decide.mpr; simp [Q,h])
    · exact ((Cert.bool true).weaken (by omega)).congr (by intro x _; simp [Q,h])
  let row (i : Fin k) := certAll (fun x j => Q x i j)
    (fun j => (pair i j).congr (by intro x _; exact decide_eq_decide.mpr Iff.rfl))
  exact (certAll (fun x i => ∀ j, Q x i j)
      (fun i => (row i).congr (by intro x _; exact decide_eq_decide.mpr Iff.rfl))).congr
    (by intro x _; apply decide_eq_decide.mpr; exact Iff.rfl)

/-- The two cost parameters are the cost of accessing the external state
and the cost of retrieving one coordinate of the current tuple. -/
abbrev TupleBody (F : Type) [Field F] [Height F] [Carrier F X] (P : X → Prop)
    (t : X → (Fin k → Fin n) → ℕ) (c : ℕ → ℕ → ℕ) : Type 1 :=
  ∀ {Y : Type} [Carrier F Y] {Q : Y → Prop} {v : Y → X} {a : ℕ},
    Cert F Q v a → (∀ y, Q y → P (v y)) →
    ∀ (f : Y → Fin k → Fin n) {r : ℕ}, (∀ i, Cert F Q (fun y => f y i) r) →
      Cert F Q (fun y => t (v y) (f y)) (c a r)

def tupleCost (n : ℕ) : ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0, c => c 1 0
  | k+1, c => (n+1) * (tupleCost n k (fun a r => c (a+1) (a+1+r)) + 4)

def certTuples [Carrier F X] {t : X → (Fin k → Fin n) → ℕ} {c : ℕ → ℕ → ℕ}
    (h : TupleBody F P t c) :
    Cert F P (fun x => ∑ f, t x f) (tupleCost n k c) := by
  induction k generalizing X c with
  | zero =>
    let empty : X → Fin 0 → Fin n := fun _ => Fin.elim0
    let z := h (Cert.id (F := F) (P := P)) (fun _ hx => hx)
      empty (r := 0) (fun i => Fin.elim0 i)
    exact z.congr (fun x _ => (sum_tuples_zero (t x)).symm)
  | succ k ih =>
    let Q (p : X × Fin n) := P p.1
    let t' (p : X × Fin n) (q : Fin k → Fin n) := t p.1 (Fin.cons p.2 q)
    let c' (a r : ℕ) := c (a+1) (a+1+r)
    have h' : TupleBody F Q t' c' := by
      intro Y _ S v a hv hs q r hq
      refine h hv.fst hs (fun y => Fin.cons (v y).2 (q y)) (r := a+1+r) ?_
      intro i
      cases i using Fin.cases with
      | zero => exact (hv.snd.weaken (Nat.le_add_right _ _)).congr (by simp)
      | succ j => exact ((hq j).weaken (Nat.le_add_left _ _)).congr (by simp)
    let tail := ih h'
    let u (x : X) (i : Fin n) := ∑ q, t' (x,i) q
    have loop : Cert F P (fun x => ∑ i, u x i) (tupleCost n (k+1) c) := by
      exact (Cert.sumN (P := P) (f := u) tail).weaken (by rw [Fintype.card_fin]; exact le_rfl)
    exact loop.congr (fun x _ => (sum_tuples_succ (t x)).symm)

section Polynomial
variable {s N R B : X → ℕ}

theorem pbound_allCost (k : ℕ) (hb : PBound s B) :
    PBound s (fun x => allCost k (B x)) :=
  ((PBound.const k).mul (hb.add (.const 2))).add (.const 1)

theorem pbound_strictCost (k : ℕ) (hr : PBound s R) :
    PBound s (fun x => strictCost k (R x)) :=
  pbound_allCost k (pbound_allCost k
    (((hr.add (.const 1)).add (hr.add (.const 1))).add (.const 1)))

theorem pbound_tupleCost (k : ℕ) {C : X → ℕ → ℕ → ℕ} (hn : PBound s N)
    (hc : ∀ {a r : X → ℕ}, PBound s a → PBound s r →
      PBound s (fun x => C x (a x) (r x))) :
    PBound s (fun x => tupleCost (N x) k (C x)) := by
  induction k generalizing C with
  | zero => exact hc (.const 1) (.const 0)
  | succ k ih =>
    let C' (x : X) (a r : ℕ) := C x (a+1) (a+1+r)
    have step := ih (C := C') (fun ha hr =>
      hc (ha.add (.const 1)) ((ha.add (.const 1)).add hr))
    exact (hn.add (.const 1)).mul (step.add (.const 4))

end Polynomial
end BoundedRank.WS
