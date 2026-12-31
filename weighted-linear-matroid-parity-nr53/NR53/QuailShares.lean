import NR53.DeckShape
import NR53.RecoveryLabels

/-! The real position of a child is different from every other slot on either orientation. Only selected tips receive row credits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
variable {V : Type} [Fintype V] {x : Deck} {k : ℕ} {b : Bool}
  {t : V → Fin n} {w : V → ℕ}

def location (x : Deck) : Fin (x.n true) ⊕ Fin (x.n false) → ℕ :=
  Sum.elim (fun i => x.atSlot true i.val) (fun i => x.atSlot false i.val)

theorem separate (x : Deck) : Function.Injective (location x) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Fin.ext
      ((enumerate_spec (x.take true) x.1).inject _ i.isLt _ j.isLt h))
  · have e := (Deck.taken (x:=x) (b:=true) i.isLt).2.2.symm.trans
      ((congrArg x.row h).trans (Deck.taken (x:=x) (b:=false) j.isLt).2.2)
    contradiction
  · have e := (Deck.taken (x:=x) (b:=false) i.isLt).2.2.symm.trans
      ((congrArg x.row h).trans (Deck.taken (x:=x) (b:=true) j.isLt).2.2)
    contradiction
  exact congrArg Sum.inr (Fin.ext
    ((enumerate_spec (x.take false) x.1).inject _ i.isLt _ j.isLt h))

def shares (t : V → Fin n) (w : V → ℕ) (k : ℕ) :=
  ∑ i, if (t i).val = k then w i else 0

theorem share_of (h : Function.Injective t) (w : V → ℕ) (i : V) :
    shares t w (t i).val = w i := by
  unfold shares
  rw [sum_eq_single i]
  · simp
  · intro j _ e
    exact ite_eq_right fun g => e (h (Fin.ext g))
  · simp

/-! Assign row weights to the two physical arrays by their selected label. The sum cannot increase. -/
theorem one_share (x : Deck) (k a : ℕ) :
    ∑ i, (if k = location x i then a else 0) ≤ a := by
  by_cases h : ∃ i, k = location x i
  · obtain ⟨i,rfl⟩ := h
    rw [sum_eq_single i]
    · simp
    · intro j _ d
      exact ite_eq_right fun g => d (separate x g.symm)
    · simp
  push Not at h
  simp [h]

theorem sum_shares (x : Deck) (t : V → Fin n) (e : ∑ i, w i ≤ m) :
    (∑ i : Fin (x.n true), shares t w (x.atSlot true i.val)) +
      ∑ i : Fin (x.n false), shares t w (x.atSlot false i.val) ≤ m := by
  have a : ∑ j, shares t w (location x j) ≤ ∑ i, w i := by
    unfold shares
    rw [sum_comm]
    exact sum_le_sum (fun i _ => one_share x (t i).val (w i))
  rw [Fintype.sum_sum_type] at a
  exact a.trans e

end NR53.Recovery.Upper
