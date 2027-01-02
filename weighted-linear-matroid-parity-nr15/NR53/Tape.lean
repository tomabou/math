import NR53.Toggle

/-! Canonical, finitely written representations of ordered lists
of identifiers. Appending one identifier writes a single cell. -/
set_option autoImplicit false
namespace NR53.Tape
open Finset
variable {V : Type} {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

def raw (e : V → ℕ) (p : List V) : Ids :=
  (p.length,fun i => (p[i]?.map e).getD 0)

def nil : Ids := (0,fun _ => 0)
def push (p : Ids) (x : ℕ) : Ids := (p.1+1,store p.2 p.1 x)

theorem at_id (e : V → ℕ) (p : List V) (i : ℕ) (h : i < p.length) :
    (raw e p).2 i = e p[i] := by simp [raw,h]

@[simp] theorem raw_nil (e : V → ℕ) : raw e [] = nil := by simp [raw,nil]

theorem push_raw (e : V → ℕ) (p : List V) (x : V) :
    push (raw e p) (e x) = raw e (p ++ [x]) := by
  apply Prod.ext
  · simp [push,raw]
  funext i
  change store _ p.length (e x) i = _
  rcases lt_trichotomy i p.length with h|h|h
  · rw [store_other _ _ h.ne]
    simp only [raw,List.getElem?_append_left h]
  · subst i; simp [raw]
  · rw [store_other _ _ h.ne']
    simp only [raw,List.getElem?_eq_none h.le,
      List.getElem?_eq_none (show (p ++ [x]).length ≤ i by simp; omega)]

def glueSize (w : Ids × Ids × ℕ) := w.1.1 + (w.2.1.1 - w.2.2)

def glueAt (w : Ids × Ids × ℕ) (i : ℕ) :=
  if i < w.1.1 then w.1.2 i else w.2.1.2 (w.2.1.1 - 1 - (i - w.1.1))

def glue (w : Ids × Ids × ℕ) : Ids :=
  (glueSize w,tab 0 (glueSize w) (glueAt w))

theorem glue_raw (e : V → ℕ) (p q : List V) (k : ℕ) :
    glue (raw e p,raw e q,k) = raw e (p ++ (q.drop k).reverse) := by
  have len : glueSize (raw e p,raw e q,k) = (p ++ (q.drop k).reverse).length := by
    simp [glueSize,raw]
  apply Prod.ext len
  funext i
  unfold glue
  rw [len]
  dsimp only
  by_cases h : i < (p ++ (q.drop k).reverse).length
  · rw [tab_in _ _ h]
    unfold glueAt
    split
    next t =>
      change i < p.length at t
      simp only [raw,List.getElem?_append_left t]
    next t =>
      change ¬ i < p.length at t
      simp only [List.length_append,List.length_reverse,List.length_drop] at h
      simp only [raw]
      rw [List.getElem?_append_right (le_of_not_gt t),
        List.getElem?_reverse (by simp; omega),List.getElem?_drop,List.length_drop]
      rw [show k+(q.length-k-1-(i-p.length))=q.length-1-(i-p.length) by omega]
  · rw [tab_out _ _ (le_of_not_gt h)]
    simp only [raw,List.getElem?_eq_none (le_of_not_gt h)]
    rfl

end NR53.Tape
