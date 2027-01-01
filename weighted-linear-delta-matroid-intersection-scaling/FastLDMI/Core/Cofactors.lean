import LDMI.Linear
import Mathlib.Data.Fintype.EquivFin

/-!
# A division-free test for alternating principal minors

We use anticommuting deletion operators. They give expansion at *any*
vertex and the kernel identity without dividing by two. The Pfaffian
is used in correctness proofs only, never as a unit-cost operation.
-/
open Finset LDMI

namespace FastLDMI.Pf

noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]

def orient (K : Type) [Field K] (x y : V) : K :=
  if Fintype.equivFin V y < Fintype.equivFin V x then -1 else 1

omit [DecidableEq V] in
theorem orient_swap {x y : V} (h : x ≠ y) :
    orient K x y = - orient K y x := by
  have ne := (Fintype.equivFin V).injective.ne h
  rcases lt_or_gt_of_ne ne with h|h
  · simp [orient, h, not_lt_of_gt h]
  · simp [orient, h, not_lt_of_gt h]

def sign (K : Type) [Field K] (s : Finset V) (x : V) : K :=
  ∏ j ∈ s, orient K x j

omit [DecidableEq V] in
theorem sign_ne_zero (s : Finset V) (x : V) : sign K s x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold orient
  split <;> simp

theorem sign_swap {x y : V} {s : Finset V} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    sign K s x * sign K (s.erase x) y = -(sign K s y * sign K (s.erase y) x) := by
  have ax : sign K s x = sign K (s.erase y) x * orient K x y :=
    (prod_erase_mul s _ hy).symm
  have ay : sign K s y = sign K (s.erase x) y * orient K y x :=
    (prod_erase_mul s _ hx).symm
  rw [ax, ay, orient_swap hne, mul_neg, neg_mul]
  congr 1
  ac_rfl

abbrev Series (V K : Type) := Finset V → K

def del (x : V) (f : Series V K) (s : Finset V) : K :=
  if x ∈ s then sign K s x * f (s.erase x) else 0

@[simp] theorem del_self (x : V) (f : Series V K) (s : Finset V) :
    del x (del x f) s = 0 := by simp [del]

theorem del_swap (x y : V) (f : Series V K) (s : Finset V) :
    del x (del y f) s = -del y (del x f) s := by
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · by_cases h : x = y
      · subst x; simp
      simp only [del, hx, hy, mem_erase, h, Ne.symm h, and_self, ne_eq,
        not_false_eq_true, if_true, ← mul_assoc, sign_swap hx hy h, neg_mul]
      rw [erase_right_comm]
    · simp [del, hx, hy]
  · simp [del, hx]

theorem del_swap_in (z x y : V) (f : Series V K) (s : Finset V) :
    del z (del x (del y f)) s = -del z (del y (del x f)) s := by
  conv_lhs => rw [del]
  conv_rhs => rw [del]
  split
  · rw [del_swap x y, mul_neg]
  · simp

theorem del_move (x y z : V) (f : Series V K) :
    del x (del y (del z f)) = del z (del x (del y f)) := by
  funext s
  rw [del_swap_in, del_swap x z, neg_neg]

theorem del_pairs (x y z w : V) (f : Series V K) :
    del x (del y (del z (del w f))) = del z (del w (del x (del y f))) := by
  rw [del_move x y z, del_move x y w]

theorem del_sum {ι : Type} [Fintype ι] (x : V) (a : ι → K)
    (g : ι → Series V K) (s : Finset V) :
    del x (fun t => ∑ j, a j * g j t) s = ∑ j, a j * del x (g j) s := by
  unfold del
  by_cases h : x ∈ s
  · simp only [h, if_true, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  · simp [h]

/-- The row expansion operator. -/
def row (A : Mat V K) (x : V) (f : Series V K) (s : Finset V) :=
  ∑ y, A x y * del x (del y f) s

private theorem del_row (A : Mat V K) (x y z : V) (f : Series V K) (s : Finset V) :
    del x (del y (row A z f)) s =
      ∑ w, A z w * del x (del y (del z (del w f))) s := by
  let g := fun w => del z (del w f)
  have h : del y (row A z f) = fun t => ∑ w, A z w * del y (g w) t :=
    funext fun t => del_sum y (A z) g t
  rw [h]
  exact del_sum x (A z) (fun w => del y (g w)) s

theorem row_comm (A : Mat V K) (x z : V) (f : Series V K) (s : Finset V) :
    row A x (row A z f) s = row A z (row A x f) s := by
  conv_lhs => rw [row]
  conv_rhs => rw [row]
  simp only [del_row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  rw [del_pairs x y z w, mul_left_comm]

/-- The only summand lost by expanding a second row is the edge
joining the two expansion vertices. -/
private theorem row_second {A : Mat V K} {s : Finset V} (f : Series V K)
    (x z : V) (xz : x ≠ z) (hz : z ∈ s)
    (h : ∀ t ⊂ s, z ∈ t → f t = row A z f t) :
    row A x f s = A x z * del x (del z f) s + row A x (row A z f) s := by
  have lose : del x (del z (row A z f)) s = 0 := by
    rw [del_row]
    refine sum_eq_zero fun w _ => ?_
    simp [del]
  conv_lhs => rw [row]
  conv_rhs => rhs; rw [row]
  rw [← add_sum_erase _ _ (mem_univ z),
    ← add_sum_erase _ (fun y => A x y * del x (del y (row A z f)) s) (mem_univ z),
    lose, mul_zero, zero_add]
  refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
  have ny := (mem_erase.mp hy).1
  by_cases hx : x ∈ s
  · have hsub : (s.erase x).erase y ⊂ s :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hx)
    have hmem : z ∈ (s.erase x).erase y := by simp [ny.symm, xz.symm, hz]
    simp only [del, h _ hsub hmem]
  · simp [del, hx]

/-- Recursive expansion at an arbitrary chosen member. -/
def pf (A : Mat V K) (s : Finset V) : K :=
  if h : s.Nonempty then
    let x := h.choose
    ∑ y, A x y * (sign K s x * (if y ∈ s.erase x then
      sign K (s.erase x) y * pf A ((s.erase x).erase y) else 0))
  else 1
termination_by s.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card (erase_subset ..)) (card_erase_lt_of_mem h.choose_spec)

@[simp] theorem pf_empty (A : Mat V K) : pf A ∅ = 1 := by
  rw [pf, dif_neg (by simp)]

theorem expand {A : Mat V K} (a : Alt A) {s : Finset V} {x : V} (hx : x ∈ s) :
    pf A s = row A x (pf A) s := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    have hn : s.Nonempty := ⟨x,hx⟩
    let z := hn.choose
    have hz : z ∈ s := hn.choose_spec
    have ch : pf A s = row A z (pf A) s := by
      rw [pf, dif_pos hn]
      change (∑ y, A z y * _) = _
      simp only [row, del, hz, if_true]
      rfl
    rw [ch]
    by_cases h : z = x
    · rw [h]
    rw [row_second (pf A) z x h hx (fun t ht hi => ih _ ht hi),
        row_second (pf A) x z (Ne.symm h) hz (fun t ht hi => ih _ ht hi),
        row_comm A z x, del_swap z x, a.skew z x, neg_mul_neg]

/-- Signed sub-Pfaffians after deleting a vertex. -/
def cof (A : Mat V K) (s : Finset V) (x : V) := del x (pf A) s

theorem cof_supp (A : Mat V K) (s : Finset V) : Supp s (cof A s) := by
  intro i hi; simp [cof, del, hi]

theorem mv_erase {A : Mat V K} (a : Alt A) {s : Finset V} {x : V} (hx : x ∈ s) :
    sign K s x * mv A (cof A (s.erase x)) x = pf A s := by
  rw [expand a hx]
  simp only [row, mv, cof, del, hx, if_true, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem cof_null {A : Mat V K} (a : Alt A) (s : Finset V) :
    Null A s (cof A s) := by
  refine ⟨cof_supp _ _, ?_⟩
  intro i hi
  have he (j : V) (h : j ≠ i) : del j (pf A) s = del j (row A i (pf A)) s := by
    by_cases hj : j ∈ s
    · have hi' : i ∈ s.erase j := by simp [h.symm, hi]
      conv_lhs => rw [del]
      conv_rhs => rw [del]
      rw [expand a hi']
    · simp [del,hj]
  change (∑ j, A i j * del j (pf A) s) = 0
  have hc (j : V) : A i j * del j (pf A) s =
      ∑ k, A i j * (A i k * del j (del i (del k (pf A))) s) := by
    by_cases h : j = i
    · subst j; simp [a.diag]
    · rw [he j h, show del j (row A i (pf A)) s =
          ∑ k, A i k * del j (del i (del k (pf A))) s from
            del_sum j (A i) (fun k => del i (del k (pf A))) s, mul_sum]
  simp only [hc]
  rw [← sum_product']
  refine sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · rintro ⟨j,k⟩ _
    change A i j * (A i k * del j (del i (del k (pf A))) s) +
      A i k * (A i j * del k (del i (del j (pf A))) s) = 0
    rw [del_move j i k, del_swap_in k j i, mul_neg, mul_neg, neg_add_eq_zero]
    ac_rfl
  · rintro ⟨j,k⟩ _ nz eq
    have h : k = j := congrArg Prod.fst eq
    subst k
    apply nz
    change A i j * (A i j * del j (del i (del j (pf A))) s) = 0
    rw [del_move j i j]; simp
  · rintro ⟨j,k⟩ _; simp
  · rintro ⟨j,k⟩ _; rfl

end
end FastLDMI.Pf
