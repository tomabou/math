import NR53.Rank
import NR53.Slots
import NR53.ScanIds
import NR53.PaidSplit

/-! Selection by original column numbers. Very short lists are kept in their entirety without padding or square inversion. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {n t : ℕ} {X : Grid F}

def denote (n t : ℕ) (X : Grid F) : Mem Bool :=
  if n ≤ t then
    let a := back n t (eliminate n t t X).1
    tab false t (fun j => decide (a j < n))
  else fun _ => true

def basisIds (n t : ℕ) (X : Grid F) : Ids :=
  enumerate (denote n t X) t

def Records (t : ℕ) (v : Ids) :=
  (∀ i < v.1, v.2 i < t) ∧ (∀ i < v.1, ∀ j < v.1, v.2 i = v.2 j → i = j)

variable {v : Ids}

omit [Field F] [DecidableEq F] in
theorem Records.bound (h : Records t v) : v.1 ≤ t := by
  let j (i : Fin v.1) : Fin t := ⟨v.2 i.val,h.1 _ i.isLt⟩
  have a : Function.Injective j := fun i k e =>
    Fin.ext (h.2 _ i.isLt _ k.isLt (congrArg Fin.val e))
  simpa using Fintype.card_le_of_injective j a

theorem original (n t : ℕ) (X : Grid F) : Records t (basisIds n t X) := by
  have l := enumerate_spec (denote n t X) t
  exact ⟨fun i u => (l.valid i u).1,l.inject⟩

theorem denotes (u : n ≤ t) {j : ℕ} (h : j < t) :
    denote n t X j = true ↔ ∃ i < n, (eliminate n t t X).1 i = j := by
  rw [denote,ite_eq_left u]
  rw [tab_in _ _ h,decide_eq_true_eq]
  constructor
  · intro a
    by_contra! b
    rw [back_miss _ _ _ _ b] at a
    exact lt_irrefl _ a
  · rintro ⟨i,a,e⟩
    have z := (eliminate_spec (le_refl t) n X).2.back_hit a (by rw [e]; exact h)
    rw [e] at z
    rw [z]; exact a

theorem few (n t : ℕ) (X : Grid F) : (basisIds n t X).1 ≤ n := by
  by_cases u : n ≤ t
  · have w (j : Fin (basisIds n t X).1) :
        ∃ k : Fin n, (eliminate n t t X).1 k.val = (basisIds n t X).2 j.val := by
      obtain ⟨a,b⟩ := (enumerate_spec (denote n t X) t).valid j.val j.isLt
      obtain ⟨k,v,h⟩ := (denotes (X:=X) u a).mp b
      exact ⟨⟨k,v⟩,h⟩
    choose k eq using w
    have inj : Function.Injective k := by
      intro i j e
      apply Fin.ext
      apply (original n t X).2 _ i.isLt _ j.isLt
      rw [← eq i,← eq j,e]
    simpa using Fintype.card_le_of_injective k inj
  exact (original n t X).bound.trans (le_of_not_ge u)

end NR53.Force
