import GMP.Near.Bins.Plans
import GMP.Near.Fixed.Repetition

/-!
# Allocating spill slots without summing rounded lengths

Owner u has one reference per direct bin. For each threshold
it also has q(u+1)-q(u) positions for individual entries, where
q(u) is u plus the quotient of the owner offset by p. This
difference is large enough for a whole part, and the total
number of positions telescopes.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def heads (x : Epoch) := owners (file x.1)
def direct (x : Epoch) := volume (file x.1)
def scale (x : Epoch) (u : ℕ) := u+first x.1.1.2 u / parts (file x.1)
def gap (x : Epoch) (u : ℕ) := scale x (u+1)-scale x u

def base (x : Epoch) (u : ℕ) := u*direct x + x.2.size*scale x u
def slots (x : Epoch) := base x (heads x)
def spanSize (v : Epoch × ℕ) := base v.1 (v.2+1)-base v.1 v.2

def headFormula : Formula Bit heads := by fixed_formula
def spanFormula : Formula Bit spanSize := by fixed_formula

def runs := Fixed.runs headFormula spanFormula

theorem checkedRuns : Checked Bit (fun x => keep x (runs x)) :=
  Fixed.checkedRuns headFormula spanFormula

variable {x : Epoch} {i j u : ℕ}

theorem Correct.base_zero (h : Correct x) : base x 0 = 0 := by
  simp only [base,scale,h.1.ready.zero,Nat.zero_div,Nat.zero_add,Nat.mul_zero,Nat.zero_mul]

theorem Correct.slots_eq (h : Correct x) :
    slots x = binCount x.1+x.2.size*(heads x+length x.1/parts (file x.1)) := by
  rw [slots,base,scale,show first x.1.1.2 (heads x) = length x.1 from h.1.ready.top]
  rfl

theorem Correct.scale_mono (h : Correct x) (le : i ≤ j) (hj : j ≤ heads x) :
    scale x i ≤ scale x j :=
  Nat.add_le_add le (Nat.div_le_div_right (h.1.ready.mono le hj))

theorem Correct.base_mono (h : Correct x) (i j) (le : i ≤ j) (hj : j ≤ heads x) :
    base x i ≤ base x j :=
  Nat.add_le_add (Nat.mul_le_mul_right _ le)
    (Nat.mul_le_mul_left _ (h.scale_mono le hj))

theorem Correct.gap_ge (h : Correct x) (hu : u < heads x) :
    width (file x.1) x.1.1.2 u ≤ gap x u := by
  have sum := @Nat.div_add_div_le_add_div (first x.1.1.2 u) (number x.1.1.2 u)
    (parts (file x.1))
  have eq : first x.1.1.2 u+number x.1.1.2 u = first x.1.1.2 (u+1) :=
    Nat.add_sub_of_le (h.1.ready.le hu)
  rw [eq] at sum
  unfold width gap scale
  omega

theorem Correct.gap_pos (h : Correct x) (hu : u < heads x) : 0 < gap x u :=
  (width_pos _ _ _).trans_le (h.gap_ge hu)

theorem Correct.base_succ (h : Correct x) (hu : u < heads x) :
    base x (u+1) = base x u + (direct x + x.2.size*gap x u) := by
  have eq : scale x (u+1) = scale x u+gap x u :=
    (Nat.add_sub_of_le (h.scale_mono (Nat.le_succ _) hu)).symm
  rw [base,base,eq,Nat.succ_mul,Nat.mul_add]
  omega

theorem runs_spec : ∃ C, ∀ x, Correct x →
    Repeated (heads x) (base x) (runs x).1 ∧
      (runs x).2 ≤ C*(heads x+1)+6*slots x := by
  obtain ⟨C,h⟩ := Fixed.runs_spec headFormula spanFormula
  refine ⟨C,?_⟩
  intro x ok
  exact h x (base x) ok.base_zero
    (fun i hi => ok.base_mono _ _ (Nat.le_succ i) hi) (fun _ _ => rfl)

end GMP.Near.Bins
