import NR53.ReduceCorrect
import NR53.DuoForest

/-! Scalar reads of a bounded prefix of a reverse postorder stack. Truncating a stack only changes its logical length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
namespace Duo
variable {j r : ℕ} {L : Set (Fin n)} {i₀ j₀ : Fin n}

def cut (t : Replace.Packet F) (k : ℕ) : Replace.Packet F := (t.1-k,t.2)
def head (t : Replace.Packet F) := fetch t (t.1-1)
def area (x : Item F) := x.1.2.2.2.2
def On (n : ℕ) (x : Item F) (L : Set (Fin n)) := ∀ i : Fin n, area x i.val ↔ i ∈ L

theorem read_again (h : Read (orderTag n t) 0 xs) (e : xs.length ≤ u.1)
    (f : ∀ k < xs.length, fetch u k = fetch t k) : Read (orderTag n u) 0 xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [Read,Nat.zero_add,has_note] at h ⊢
    rw [f _ (Nat.lt_succ_self _)]
    exact ⟨⟨e,h.1.2⟩,ih h.2 (Nat.le_of_succ_le e) (fun k g => f k (by simp;omega))⟩

theorem remove (g : Stack n t (a::xs)) :
    Note n (head t) a ∧ Stack n (cut t 1) xs := by
  obtain ⟨b,r⟩ := g
  rw [Read,Nat.zero_add,has_note] at r
  have y : t.1-1 = xs.length := by rw [b,List.length_cons];omega
  exact ⟨by rw [head,y];exact r.1.2,y,read_again r.2 y.ge (fun _ _ => rfl)⟩

theorem cut_next (t : Replace.Packet F) (k : ℕ) :
    cut (cut t 1) k = cut t (k+1) := by
  simp [cut,Nat.sub_sub,Nat.add_comm k]

theorem cut_ok (g : Stack n t xs) (k : ℕ) :
    Stack n (cut t k) (xs.drop k) := by
  induction k generalizing xs t with
  | zero =>
    simpa only [cut,Nat.sub_zero,Prod.mk.eta,List.drop_zero] using g
  | succ k ih =>
    cases xs with
    | nil =>
      exact ⟨by simp [cut,g.1],by simp [Read]⟩
    | cons a xs =>
      rw [List.drop_succ_cons,← cut_next]
      exact ih (remove g).2

/-! Accumulate a fixed number of old rows using four field registers and two price differences. -/
abbrev Acc (F : Type) := Four F × ℤ × ℤ

def applyOne (i j : ℕ) (x : Item F) (m : Acc F) : Acc F :=
  let k := x.1.1
  let l := x.1.2.2.2.1
  ((if k = i then upper (x.2 j) m.1 else lower (x.2 i) m.1),
    m.2.1 + (if k = i then l else -l),m.2.2 + (if k = j then l else -l))

def peek (i j : ℕ) : ℕ → Replace.Packet F → Acc F
  | 0,_ => (eye F,0,0)
  | k+1,t => applyOne i j (head t) (peek i j k (cut t 1))

def value (i j : Fin n) (xs : List (Slip F (Fin n))) : Acc F :=
  (matrixTwo i j xs,shift i xs,shift j xs)

theorem read_one (h : Note n x a) (i j : Fin n) (xs : List (Slip F (Fin n))) :
    applyOne i.val j.val x (value i j xs) = value i j (a::xs) := by
  simp only [applyOne,value,h.pin,h.row,h.time,matrixTwo,nextTwo,Fold.shift,Fin.val_inj]

theorem peek_ok (m : Stack n t xs) (h : k ≤ xs.length) (i j : Fin n) :
    peek i.val j.val k t = value i j (xs.take k) := by
  induction k generalizing t xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      obtain ⟨a,b⟩ := remove m
      rw [peek,ih b (Nat.le_of_succ_le_succ h),List.take_succ_cons,read_one a]

abbrev Recipe (F : Type) := ℕ × ℕ × ℤ × ℤ × ℤ × Four F

def material [DecidableEq F] (x y : Item F) (t : Replace.Packet F) : Recipe F :=
  let i := x.1.1
  let j := y.1.1
  let r := peek i j 5 t
  let s := applyOne i j y r
  let w := applyOne i j x s
  (i,j,x.1.2.2.1 - s.2.1,y.1.2.2.1 - r.2.2,w.2.1,factors w.1)

def dataOf [DecidableEq F] (a b : Slip F (Fin n)) (ys : List (Slip F (Fin n))) : Recipe F :=
  (a.center.val,b.center.val,firstCost a (b::ys),firstCost b ys,shift a.center (a::b::ys),
    factors (matrixTwo a.center b.center (a::b::ys)))

theorem material_ok [DecidableEq F] (h : Note n x a) (g : Note n y b)
    (m : Stack n t xs) (v : 5 ≤ xs.length) :
    material x y t = dataOf a b (xs.take 5) := by
  dsimp only [material]
  rw [h.pin,g.pin,h.base,g.base,peek_ok m v,read_one g,read_one h]
  rfl

end Duo

end NR53.Branched.Reduce
