import NR53.ReduceStep
import NR53.FoldForest

/-! The stack scanned in increasing slot order denotes the folded forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}

def Stack (n : ℕ) (t : Replace.Packet F) (xs : List (Slip F (Fin n))) :=
  t.1 = xs.length ∧ Read (orderTag n t) 0 xs

theorem keep (m : Read (orderTag n t) 0 xs) (h : xs.length ≤ k) :
    Read (orderTag n (put n t k x)) 0 xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    simp only [Read,Nat.zero_add,has_note] at m ⊢
    have e : xs.length < k := h
    refine ⟨⟨e.trans (Nat.lt_succ_self _),?_⟩,ih m.2 e.le⟩
    have f : fetch (put n t k x) xs.length = fetch t xs.length := by
      simp [fetch,put,store,e.ne]
    rw [f]
    exact m.1.2

theorem place (m : Read (orderTag n t) 0 xs) (h : Note n x a) :
    Stack n (put n t xs.length x) (a::xs) := by
  refine ⟨rfl,?_⟩
  rw [Read,Nat.zero_add,has_note]
  refine ⟨⟨Nat.lt_succ_self _,?_⟩,keep m le_rfl⟩
  simpa only [fetch,put,store_same,Prod.mk.eta] using h

theorem add (m : Stack n t xs) (h : Note n x a) :
    Stack n (update n x t) (Fold.insert a xs) := by
  obtain ⟨e,d⟩ := m
  cases xs with
  | nil =>
    rw [update,e,List.length_nil]
    exact place (xs:=[]) d h
  | cons b xs =>
    have c := d
    rw [Read,Nat.zero_add,has_note] at c
    simp only [update,e,List.length_cons,Nat.add_sub_cancel,Nat.zero_lt_succ,
      decide_true,↓reduceIte,h.test_ok c.1.2,Fold.insert]
    split
    · exact place c.2 (h.overlay_ok c.1.2)
    exact place d h

theorem running (m : Read (orderTag n t) 0 xs) : Stack n (scanTo n t xs.length) (fold xs) := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons a xs ih =>
    rw [Read,Nat.zero_add,has_note] at m
    exact add (ih m.2) m.1.2

theorem stack (m : Read (orderTag n t) 0 xs) (e : t.1 = xs.length) :
    Stack n (pack n t) (fold xs) := by
  rw [pack,e]
  exact running m

theorem count_step (n : ℕ) (x : Item F) (t : Replace.Packet F) :
    (update n x t).1 ≤ t.1+1 := by
  simp only [update]
  split_ifs <;> simp only [put] <;> omega

theorem count (n : ℕ) (t : Replace.Packet F) : (pack n t).1 ≤ t.1 := by
  suffices ∀ k, (scanTo n t k).1 ≤ k from this _
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (count_step _ _ _).trans (Nat.succ_le_succ ih)

end NR53.Branched.Reduce
