import FastLDMI.Odd.Problem
import Mathlib.Order.Interval.Finset.Fin

/-!
# Separating the first request larger than half the physical dimension
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

def early (q : Fin (p+1)) (i : Fin q.val) : Fin p := ⟨i.val,by omega⟩
def late (q : Fin (p+1)) (i : Fin (p-q.val)) : Fin p := ⟨q.val+i.val,by omega⟩

theorem early_order (q : Fin (p+1)) : Monotone (early q) := fun _ _ h => h
theorem late_order (q : Fin (p+1)) : Monotone (late q) := fun _ _ h =>
  Nat.add_le_add_left h _

def merge (q : Fin (p+1)) (l : Solutions K d q.val) (r : Solutions K d (p-q.val)) :
    Solutions K d p := fun i =>
  if h : i.val < q.val then l ⟨i.val,h⟩ else r ⟨i.val-q.val,by omega⟩

theorem stitch {l : Solutions K d q.val} {r : Solutions K d (p-q.val)}
    (a : (P.slice (early q)).Correct l) (b : (P.slice (late q)).Correct r) :
    P.Correct (merge q l r) := by
  intro i
  rw [merge]
  split
  · rename_i h; exact a ⟨i.val,h⟩
  · rename_i h
    let j : Fin (p-q.val) := ⟨i.val-q.val,by omega⟩
    have e : late q j = i := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
    have y : Answers P.matrix (P.sets (late q j)) (P.rows (late q j)) (r j) := b j
    rw [e] at y
    exact y

namespace Problem

def small (P : Problem K d p) (i : Fin p) := (mask (P.sets i)).card ≤ d/2

instance (P : Problem K d p) : DecidablePred P.small := fun i =>
  inferInstanceAs (Decidable ((mask (P.sets i)).card ≤ d/2))

def cut (P : Problem K d p) : Fin (p+1) :=
  ⟨(univ.filter P.small).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem Valid.cut_iff (v : P.Valid) (i : Fin p) : P.small i ↔ i.val < P.cut.val := by
  have w (a b : Fin p) (h : a ≤ b) (e : P.small b) : P.small a :=
    (card_le_card (v.order a b h)).trans e
  constructor
  · intro g
    have t : Iic i ⊆ univ.filter P.small :=
      fun j h => mem_filter.mpr ⟨mem_univ _,w j i (mem_Iic.mp h) g⟩
    have u := card_le_card t
    rw [Fin.card_Iic] at u
    exact u
  · intro g
    by_contra y
    have t : univ.filter P.small ⊆ Iio i := by
      intro j h
      apply mem_Iio.mpr
      exact lt_of_not_ge (fun a => y (w i j a (mem_filter.mp h).2))
    have u := card_le_card t
    rw [Fin.card_Iio] at u
    exact g.not_ge u

def lastSmall (P : Problem K d p) (q : Fin (p+1)) : Flags d :=
  if h : 0 < q.val then P.sets ⟨q.val-1,by omega⟩ else fun _ => false

def firstLarge (P : Problem K d p) (q : Fin (p+1)) : Flags d :=
  if h : q.val < p then P.sets ⟨q.val,h⟩ else fun _ => false

theorem Valid.left (v : P.Valid) :
    (P.slice (early P.cut)).Covers (P.lastSmall P.cut) ∧
      (mask (P.lastSmall P.cut)).card ≤ d/2 := by
  constructor
  · intro i
    rw [lastSmall,dif_pos (show 0 < P.cut.val by have := i.isLt; omega)]
    exact v.order _ _ (show i.val ≤ P.cut.val - 1 by omega)
  · rw [lastSmall]
    split
    · rename_i h
      exact (v.cut_iff _).mpr (by dsimp; omega)
    · simp [mask]

theorem Valid.right (v : P.Valid) :
    (P.slice (late P.cut)).Common (P.firstLarge P.cut) := by
  intro i
  rw [firstLarge,dif_pos (show P.cut.val < p by have := i.isLt; omega)]
  exact v.order _ _ (Nat.le_add_right _ i.val)

theorem Valid.large (v : P.Valid) (h : P.cut.val < p) :
    d/2 < (mask (P.firstLarge P.cut)).card ∧
    BorderedLine P.matrix (mask (P.firstLarge P.cut)) (P.rows ⟨P.cut.val,h⟩) := by
  rw [firstLarge,dif_pos h]
  exact ⟨lt_of_not_ge (mt (v.cut_iff ⟨P.cut.val,h⟩).mp (lt_irrefl _)),v.lines _⟩

end Problem
end
end FastLDMI.Odd
