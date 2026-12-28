import GMP.Near.Bins.Links

/-!
# The outer directory of copy-specific lists

Each copy receives an entire consecutive block of slots. The
owner intervals within it have the same endpoints, translated
by a multiple of the block length.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def address (x : Epoch) (l u : ℕ) := join (heads x) l u

def boundary (x : Epoch) (i : ℕ) :=
  i/heads x*slots x + base x (i%heads x)

def boundFormula : Formula Bit (fun v : (Epoch × ℕ) × ℕ => boundary v.1.1 v.2) := by
  fixed_formula

def copiesFormula : Formula Bit (fun z : Epoch × ℕ => z.2*heads z.1) := by fixed_formula

def outer := table copiesFormula (intervalFormula boundFormula) (0,0)

theorem checkedOuter : Checked Bit (fun z => keep z (outer z)) :=
  checkedTable copiesFormula (intervalFormula boundFormula) (0,0)

variable {x : Epoch} {q : Queue} {r : Prefix.Links} {f : Prefix.Directory}
    {l u i j n : ℕ} {R : Rule x}

theorem Correct.boundary_zero (h : Correct x) : boundary x 0 = 0 := by
  simp [boundary,h.base_zero]

theorem Correct.boundary_top (h : Correct x) (l : ℕ) :
    boundary x (l*heads x) = l*slots x := by
  by_cases zero : heads x = 0
  · simp [zero,h.boundary_zero,slots,h.base_zero]
  rw [boundary,Nat.mul_div_cancel l (Nat.pos_of_ne_zero zero),Nat.mul_mod_left,
    h.base_zero,Nat.add_zero]

theorem Correct.boundary_at (h : Correct x) (l : ℕ) (hu : u ≤ heads x) :
    boundary x (address x l u) = l*slots x+base x u := by
  rcases hu.eq_or_lt with rfl|lt
  · rw [address,join,← Nat.succ_mul,h.boundary_top,Nat.succ_mul]
    rfl
  have pos := (Nat.zero_le _).trans_lt lt
  rw [address,join,Nat.add_comm,boundary,Nat.add_mul_div_right _ _ pos,
    Nat.add_mul_mod_self_right,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_add]

theorem address_succ (x : Epoch) (l u : ℕ) :
    address x l u + 1 = address x l (u+1) := Nat.add_assoc _ _ _

theorem Correct.boundary_mono (h : Correct x) (le : i ≤ j) (hj : j ≤ n*heads x) :
    boundary x i ≤ boundary x j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j le ih =>
    have pos : 0 < heads x := Nat.pos_of_ne_zero fun eq => by
      rw [eq,Nat.mul_zero] at hj
      omega
    have small := Nat.mod_lt j pos
    have eq : j = address x (j/heads x) (j%heads x) := by
      rw [address,join,Nat.mul_comm]
      exact (Nat.div_add_mod ..).symm
    refine (ih (by omega)).trans ?_
    conv => lhs; arg 2; rw [eq]
    conv => rhs; arg 2; rw [eq]
    rw [address_succ,h.boundary_at _ small.le,h.boundary_at _ small]
    exact Nat.add_le_add_left (h.base_mono _ _ (Nat.le_succ _) small) _

def Outer (R : Rule x) (f : Prefix.Directory) :=
  Intervals (R.copies*heads x) (boundary x) f

theorem outer_spec : ∃ C, ∀ x (R : Rule x), Correct x →
    let z := outer (x,R.copies)
    Outer R z.1 ∧ z.2 ≤ C*(R.copies*heads x+1) := by
  obtain ⟨C,table⟩ := table_spec copiesFormula (intervalFormula boundFormula) (0,0)
  refine ⟨C,?_⟩
  intro x R h
  obtain ⟨ok,cost⟩ := table (x,R.copies)
  exact ⟨intervals_of_exact ok h.boundary_zero (fun _ _ le hj => h.boundary_mono le hj),cost⟩

theorem Outer.mass (h : Outer R f) (ok : Correct x) :
    Prefix.mass f = capacity R :=
  (Intervals.mass h).trans (ok.boundary_top R.copies)

theorem Outer.listed {E : Type} (h : Outer R f) (ok : Correct x)
    (W : Prefix.World E) (routed : Routed R q r) : Prefix.Listed (W.indirect r) f :=
  Intervals.listed h _ ((ok.boundary_top _).trans routed.size.symm).le

theorem Outer.span (h : Outer R f) (ok : Correct x) (hl : l < R.copies) (hu : u < heads x) :
    Prefix.span f (address x l u) =
      (l*slots x+base x u,l*slots x+base x (u+1)) := by
  rw [h.cell (address x l u) (join_lt hl hu),address_succ,ok.boundary_at _ hu.le,ok.boundary_at _ hu]

end GMP.Near.Bins
