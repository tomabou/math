import NR53.ReduceCorrect
import NR53.DuoMatrix
import NR53.DuoStack

/-! Write a replacement into a previously occupied position, reusing the whole membership mask and recording both nonzero candidates separately. -/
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

def row (i j : ℕ) (c : F) : Mem F := store (store (fun _ => 0) j c) i 1

def retag (z : Item F) (i j : ℕ) (x l : ℤ) (c : F) : Item F :=
  ((i,z.1.2.1,x,l,z.1.2.2.2.2),row i j c)

def writeAt (n : ℕ) (t : Replace.Packet F) (i j : ℕ) (x l : ℤ) (c : F) :=
  put n t t.1 (retag (fetch t t.1) i j x l c)

theorem row_eq (d : i₀ ≠ j₀) (c : F) (i : Fin n) :
    row i₀.val j₀.val c i.val = wire i₀ j₀ c i := by
  by_cases e : i = i₀
  · subst i
    rw [wire_valid d,row,store_same]
  have a : i.val ≠ i₀.val := fun g => e (Fin.ext g)
  rw [row,store_other _ _ a]
  by_cases v : i = j₀
  · subst i
    rw [wire_cross d,store_same]
  have b : i.val ≠ j₀.val := fun g => v (Fin.ext g)
  rw [store_other _ _ b,wire_off _ (by simp [e,v])]

theorem kept_mask (n i j k : ℕ) (t : Replace.Packet F) (x l : ℤ) (c : F) :
    ((writeAt n t i j x l c).2.1.2 k).2.2.2.2 = (t.2.1.2 k).2.2.2.2 := by
  simp only [writeAt,put,store]
  split
  next e => subst k; rfl
  rfl

/-! After truncation, the next k storage positions already have the membership masks needed for replacement. -/
structure Room (n : ℕ) (t : Replace.Packet F) (xs : List (Slip F (Fin n)))
    (L : Set (Fin n)) (k : ℕ) : Prop where
  stack : Stack n t xs
  reserve : ∀ j < k, On n (fetch t (t.1+j)) L

theorem prepare (h : Stack n t xs) (l : k ≤ xs.length) (v : SingleZone L (xs.take k)) :
    Room n (cut t k) (xs.drop k) L k := by
  refine ⟨cut_ok h _,?_⟩
  induction k generalizing t xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at l
    | cons a xs =>
      obtain ⟨d,b⟩ := remove h
      rw [List.take_succ_cons] at v
      have r := ih b (Nat.le_of_succ_le_succ l) v.tail
      rw [cut_next] at r
      intro j g
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with e|rfl
      · exact r _ e
      have u : (cut t (j+1)).1+j = t.1-1 := by
        change t.1 - (j+1) + j = t.1-1
        rw [List.length_cons] at l
        rw [h.1,List.length_cons];omega
      rw [u,← v a (List.mem_cons_self ..)]
      exact d.area

theorem Room.write (h : Room n t xs L (k+1)) (d : i₀ ≠ j₀) (e : ({i₀,j₀} : Set (Fin n)) = L)
    (x l : ℤ) (c : F) :
    Room n (writeAt n t i₀.val j₀.val x l c) (slipAt i₀ j₀ x l c::xs) L k := by
  constructor
  · have g : Note n (retag (fetch t t.1) i₀.val j₀.val x l c) (slipAt i₀ j₀ x l c) := by
      refine ⟨?_,rfl,rfl,rfl,row_eq d c⟩
      change On n (fetch t t.1) ({i₀,j₀} : Set (Fin n))
      rw [e];exact h.reserve 0 (by omega)
    rw [writeAt]
    have m := place h.stack.2 g
    rwa [← h.stack.1] at m
  intro j w a
  change ((writeAt n t i₀.val j₀.val x l c).2.1.2 (t.1+1+j)).2.2.2.2 a.val ↔ _
  rw [kept_mask,Nat.add_right_comm,add_assoc]
  exact h.reserve (j+1) (by omega) a

/-! Six writes implement the entire factorization, from the bottom of the stack to the top. -/
def fill (n : ℕ) (t : Replace.Packet F) (i j : ℕ) (x y z : ℤ) (R : Four F) :=
  let l := gap x y z
  let t₀ := writeAt n t j i y l 0
  let t₁ := writeAt n t₀ i j (x-l) (l+l) R.1.1
  let t₂ := writeAt n t₁ j i (y-l) (l+l) R.1.2
  let t₃ := writeAt n t₂ i j (x-l) (l+l) R.2.1
  let t₄ := writeAt n t₃ j i (y-l) (l+l) R.2.2
  writeAt n t₄ i j (x-l) (l+z) 0

def emit (n : ℕ) (t : Replace.Packet F) (q : Recipe F) :=
  fill n (cut t 6) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

theorem fill_ok (h : Room n t xs L 6) (d : i₀ ≠ j₀) (e : ({i₀,j₀} : Set (Fin n)) = L)
    (x y z : ℤ) (R : Four F) :
    Stack n (fill n t i₀.val j₀.val x y z R) (six i₀ j₀ x y z R ++ xs) := by
  let l := gap x y z
  have f := (Set.pair_comm j₀ i₀).trans e
  have t₀ := h.write d.symm f y l 0
  have t₁ := t₀.write d e (x-l) (l+l) R.1.1
  have t₂ := t₁.write d.symm f (y-l) (l+l) R.1.2
  have t₃ := t₂.write d e (x-l) (l+l) R.2.1
  have t₄ := t₃.write d.symm f (y-l) (l+l) R.2.2
  exact (t₄.write d e (x-l) (l+z) 0).stack

theorem emit_ok [DecidableEq F] (m : Stack n t (b::ys)) (h : Fits a b ys) :
    Stack n (emit n t (dataOf a b (ys.take 5))) (rewriteTwo a b (ys.take 5) ++ ys.drop 5) := by
  have l : 6 ≤ (b::ys).length := Nat.succ_le_succ h.1
  have w : SingleZone a.domain ((b::ys).take 6) := by
    rw [List.take_succ_cons]
    intro c u
    rcases List.mem_cons.mp u with rfl|u
    · exact h.2.2.2.1
    exact h.2.2.2.2 _ u
  exact fill_ok (prepare m l w) h.2.1 h.2.2.1.symm _ _ _ _

end Duo

end NR53.Branched.Reduce
