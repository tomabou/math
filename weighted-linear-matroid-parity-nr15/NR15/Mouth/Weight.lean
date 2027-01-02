import NR15.Crown.Firm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}


/-- Scale on the full width and on the initial dark rows,
together with the present row count and a threshold. -/
abbrev Scale := (ℕ × ℕ) × ℕ × ℕ
def value (p : Scale) (k : ℕ) := if k < p.2.1 then p.1.1 + 2*p.1.2 else 2*p.1.2
def mass (p : Scale) (S : Set (Fin n)) := ∑ i ∈ S.toFinset, value p i.val

variable {p : Scale} {S U V : Set (Fin n)}
theorem measure (p : Scale) (S : Set (Fin n)) :
    mass p S = p.1.1 * #(S.toFinset.filter fun i => i.val < p.2.1) +
      2*p.1.2 * #S.toFinset := by
  rw [mass,show (fun i : Fin n => value p i.val) =
    (fun i => (if i.val < p.2.1 then p.1.1 else 0) + 2*p.1.2) by
      ext i;unfold value; split <;> simp,sum_add_distrib,← sum_filter]
  simp [mul_comm]

theorem monotone (w : S ⊆ U) : mass p S ≤ mass p U :=
  sum_le_sum_of_subset fun _ h => Set.mem_toFinset.mpr (w (Set.mem_toFinset.mp h))

theorem overlap (x : S ⊆ V) (y : U ⊆ V) (z : mass p V ≤ 2*p.2.2)
    (v₁ : p.2.2 < mass p S) (v₂ : p.2.2 < mass p U) : ∃ i ∈ S, i ∈ U := by
  by_contra! h
  have d₀ : Disjoint S.toFinset U.toFinset := disjoint_left.mpr (fun i a b =>
    h i (Set.mem_toFinset.mp a) (Set.mem_toFinset.mp b))
  have w : mass p (S ∪ U) ≤ mass p V := monotone (Set.union_subset x y)
  have e : mass p (S ∪ U) = mass p S + mass p U := by
    rw [mass,Set.toFinset_union,Finset.sum_union d₀];rfl
  omega

def live (g : Fin n → ℕ) := {i | 0 < g i}
def big (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (i : Fin n) (d : ℕ) :=
  d < g i ∧ p.2.2 < mass p (zone a d i)

structure Scope (p : Scale) (a : Deck F n) (χ : Fin n → Bool) (g : Fin n → ℕ) (t : ℕ) :
    Prop where
  table : Firm a χ
  frame : Closed a g
  size : ∀ i, g i ≤ t
  budget : mass p (live g) ≤ 2*p.2.2


end NR15.Mouth
