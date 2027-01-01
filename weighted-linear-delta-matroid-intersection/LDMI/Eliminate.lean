import LDMI.Full

/-! Computing a principal pivot by at most |V| scalar double pivots.
The test in each row is just a field zero test. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
  {A B : Mat V K} {P : Finset V} {m : V → V} {x y : V} {n : ℕ}
set_option linter.unusedSectionVars false

namespace Sweep
variable (w : Sweep V)

def select (p : V → Prop) [DecidablePred p] (base : V) :=
  w.pick (fun i => decide (p i)) base

theorem selected {p : V → Prop} [DecidablePred p] (base : V)
    (h : ∃ i, p i) : p (w.select p base) := by
  obtain ⟨i,hi⟩ := h
  exact of_decide_eq_true (w.hit (p := fun j => decide (p j)) base ⟨i,decide_eq_true hi⟩)

def eliminate (base : V) (_n : ℕ) (z : Mat V K × Finset V) : Mat V K × Finset V :=
  let i := w.select (fun i => i ∈ z.2) base
  if i ∈ z.2 then
    let j := w.select (fun j => j ∈ z.2 ∧ z.1 i j ≠ 0) base
    (pivot z.1 i j,z.2 \ {i,j})
  else z

def ppt (base : V) (A : Mat V K) (P : Finset V) : Mat V K :=
  (descend (w.eliminate base) (Fintype.card V) (A,P)).1

def recover (A B : Mat V K) (P : Finset V) (i : V) :=
  w.select (fun j => j ∈ P ∧ A i j ≠ 0 ∧ B i j ≠ 0) i

def partner (base : V) (A : Mat V K) (P : Finset V) :=
  w.recover A (w.ppt base A P) P

theorem ppt_aux (base : V) (a : Alt A) (h : Reg A P) (e : P.card ≤ n) :
    let B := (descend (w.eliminate base) n (A,P)).1
    Alt B ∧ Pivot A P B := by
  induction n generalizing A P with
  | zero =>
    have z : P = ∅ := card_eq_zero.mp (by omega)
    subst P; exact ⟨a,Pivot.nil _⟩
  | succ n ih =>
    let i := w.select (fun i => i ∈ P) base
    rw [descend]
    by_cases ne : P.Nonempty
    · have hi : i ∈ P := w.selected (p := fun i => i ∈ P) base ne
      let j := w.select (fun j => j ∈ P ∧ A i j ≠ 0) base
      have hj : j ∈ P ∧ Edge A i j := by
        obtain ⟨k,hk,g,_⟩ := h.edge_minor a hi
        exact w.selected (p := fun k => k ∈ P ∧ A i k ≠ 0) base
          ⟨k,(mem_erase.mp hk).2,g⟩
      have p := pivot_correct a hj.2
      have sub : ({i,j} : Finset V) ⊆ P := by have := hj.1; grind
      have small : (P \ {i,j}).card ≤ n := by
        have := card_lt_card (sdiff_ssubset sub (by simp)); omega
      have eq : ({i,j} : Finset V) ∆ (P \ {i,j}) = P := by grind
      have hr : Reg (pivot A i j) (P \ {i,j}) := by
        rw [p.reg a (a.pivot ..),eq]; exact h
      have res := ih (a.pivot ..) hr small
      have hp := p.comp res.2
      rw [eq] at hp
      rw [show w.eliminate base n (A,P) = (pivot A i j,P \ {i,j}) from if_pos hi]
      exact ⟨res.1,hp⟩
    · have emp := not_nonempty_iff_eq_empty.mp ne
      have off : i ∉ P := by simp [emp]
      rw [show w.eliminate base n (A,P) = (A,P) from if_neg off]
      exact ih a h (by simp [emp])

theorem ppt_correct (base : V) (a : Alt A) (h : Reg A P) :
    Alt (w.ppt base A P) ∧ Pivot A P (w.ppt base A P) := w.ppt_aux base a h (card_le_univ _)

theorem recover_correct (a : Alt A) (b : Alt B) (p : Pivot A P B) (h : Rigid (Edge A) P m)
    (hx : x ∈ P) : w.recover A B P x = m x := by
  have pair : ∃ j, j ∈ P ∧ A x j ≠ 0 ∧ B x j ≠ 0 :=
    ⟨_,h.1.mem hx,(h.partner a b p hx (h.1.mem hx)).mpr rfl⟩
  have e := w.selected x pair
  exact (h.partner a b p hx e.1).mp e.2

theorem partner_correct (base : V) (a : Alt A) (h : Rigid (Edge A) P m) :
    Rigid (Edge A) P (w.partner base A P) := by
  obtain ⟨b,p⟩ := w.ppt_correct base a (h.reg a)
  have e : ∀ i ∈ P, w.partner base A P i = m i := fun _ hi => w.recover_correct a b p h hi
  exact ⟨h.1.congr e,fun n hn i hi => (h.2 _ hn _ hi).trans (e _ hi).symm⟩

end Sweep

end LDMI
