import FastLDMI.HI.Shell

/-!
# Amortization of the short-circuiting scan

Each assigned row has one position per other assigned vertex and one
position per real pair. The former is due when the labels sum to the
clock, the latter once at the discovery phase of that row. Completing
a row spends all of its due positions. A restart deliberately leaves
the row containing the first hit out of the amortized charge.
-/
namespace FastLDMI.HI
open LDMI Finset Sum

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    {B C : Board T I R K} {d lo n : ℕ} {x u : V T I R} {y : V T I R ⊕ I}

namespace Board
variable (B : Board T I R K)

def targets : Finset (V T I R ⊕ I) := B.assigned.disjSum univ

def due (x : V T I R) : V T I R ⊕ I → ℕ
  | inl v => B.level x + B.level v
  | inr _ => 2 * B.level x + 1

def current (d lo n : ℕ) (x : V T I R) : Finset (V T I R ⊕ I) :=
  B.targets.filter (fun y => x ∈ B.assigned ∧ lo ≤ B.rank x ∧ B.rank x < n ∧ B.due x y = d)

def past (d lo : ℕ) (x : V T I R) : Finset (V T I R ⊕ I) :=
  B.targets.filter (fun y =>
    x ∈ B.assigned ∧ (B.due x y < d ∨ (B.due x y = d ∧ B.rank x < lo)))

def costPrefix (d lo n : ℕ) := ∑ x, (B.current d lo n x).card

def spent (d lo : ℕ) := ∑ x, (B.past d lo x).card

omit [Fintype T] [Fintype R] in
@[simp] theorem now :
    y ∈ B.current d lo n x ↔ y ∈ B.targets ∧ x ∈ B.assigned ∧
      lo ≤ B.rank x ∧ B.rank x < n ∧ B.due x y = d := mem_filter

omit [Fintype T] [Fintype R] in
@[simp] theorem earlier :
    y ∈ B.past d lo x ↔ y ∈ B.targets ∧ x ∈ B.assigned ∧
    (B.due x y < d ∨ (B.due x y = d ∧ B.rank x < lo)) := mem_filter

omit [Fintype T] [Fintype R] in
theorem separate_cost (d lo n : ℕ) (x : V T I R) : Disjoint (B.past d lo x) (B.current d lo n x) := by
  refine disjoint_left.mpr (fun _ a b => ?_)
  obtain ⟨_,_,p⟩ := B.earlier.mp a
  obtain ⟨_,_,r,_,e⟩ := B.now.mp b
  omega

theorem account (d lo n : ℕ) :
    B.spent d lo + B.costPrefix d lo n =
      ∑ x, (B.past d lo x ∪ B.current d lo n x).card := by
  rw [spent,costPrefix,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (card_union_of_disjoint (B.separate_cost ..)).symm

theorem limit (d lo n : ℕ) :
    B.spent d lo + B.costPrefix d lo n ≤
      Fintype.card (V T I R) * (Fintype.card (V T I R) + Fintype.card I) := by
  rw [B.account]
  apply (sum_le_sum (fun x (_ : x ∈ univ) => card_le_univ
    (B.past d lo x ∪ B.current d lo n x))).trans
  simp [Fintype.card_sum]

theorem pass_clock (d lo n : ℕ) :
    B.spent d lo + B.costPrefix d lo n ≤ B.spent (d+1) 0 := by
  rw [B.account]
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y m
  rw [mem_union,B.earlier,B.now] at m
  rw [B.earlier]
  exact ⟨m.elim And.left And.left,m.elim (fun h => h.2.1) (fun h => h.2.1),.inl (by omega)⟩

end Board

variable [Field K]
namespace Advance
variable (a : Advance B C d)
include a

omit [Fintype R] in
theorem target (m : y ∈ B.targets) : y ∈ C.targets :=
  disjSum_mono a.includeLabels Subset.rfl m

omit [Fintype R] in
theorem due (mx : x ∈ B.assigned) (m : y ∈ B.targets) :
    C.due x y = B.due x y := by
  cases y with
  | inl i =>
    rw [Board.due,Board.due,a.level _ mx,a.level _ (by simpa [Board.targets] using m)]
  | inr i => rw [Board.due,Board.due,a.level _ mx]

theorem pass_event (row : u ∈ B.assigned) (low : lo ≤ B.rank u) :
    B.spent d lo + B.costPrefix d lo (B.rank u) ≤ C.spent d (C.rank u) := by
  rw [B.account]
  apply sum_le_sum
  intro x _
  apply card_le_card
  intro y m
  rw [mem_union,B.earlier,B.now] at m
  have my := m.elim And.left And.left
  have mx := m.elim (fun h => h.2.1) (fun h => h.2.1)
  rw [C.earlier,a.due mx my]
  refine ⟨a.target my,a.includeLabels mx,?_⟩
  have rank := a.ranked _ row _ mx
  omega

end Advance
end FastLDMI.HI
