import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import NR15.Tier.Forest
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Two-sided minimum degree plus the separation argument forces
a single cycle. In particular no choice of a cycle is needed. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {C E T A : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]

def incident (edges : C → Finset E) (e : E) : Finset C :=
  univ.filter (fun c => e ∈ edges c)

def degrees (edges : C → Finset E) := ∑ c, (edges c).card

omit [DecidableEq C] in
theorem double_count (edges : C → Finset E) :
    degrees edges = ∑ e, (incident edges e).card := by
  simp only [degrees, incident, card_filter]
  rw [sum_comm]
  simp

structure Separates (edges : C → Finset E) (pat : C → C → E → T) : Prop where
  local_inj : ∀ z c, c ≠ z → Set.InjOn (pat z c) (edges c)
  other : ∀ z c, c ≠ z → ∀ b, b ≠ z → b ≠ c →
    ∀ e ∈ edges c, ∀ f ∈ edges c, pat z b e = pat z b f

structure Cycle (edges : C → Finset E) : Prop where
  size : Fintype.card C = Fintype.card E
  rows : ∀ c, (edges c).card = 2
  cols : ∀ e, (incident edges e).card = 2

variable {edges : C → Finset E} {pat : C → C → E → T}

omit [DecidableEq E] in
theorem Separates.count [DecidableEq A] (h : Separates edges pat)
    (live : ∀ c, 2 ≤ (edges c).card) (z : C) (mark : E → A)
    (stable : ∀ c, c ≠ z → ∀ e ∈ edges c, ∀ f ∈ edges c, mark e = mark f) :
    (univ.image mark).card + degrees edges + 1 ≤
      Fintype.card E + Fintype.card C + (edges z).card := by
  let s := univ.erase z
  have ne (c : C) (hc : c ∈ s) : c ≠ z := (mem_erase.mp hc).1
  have a := forest (univ : Finset E) s edges (pat z) mark
    (fun _ _ => subset_univ _) (fun c _ => card_pos.mp (by have := live c; omega))
    (fun c hc => h.local_inj z c (ne c hc))
    (fun c hc b hb => h.other z c (ne c hc) b (ne b hb))
    (fun c hc => stable c (ne c hc))
  have b : (∑ c ∈ s, ((edges c).card - 1)) + s.card = ∑ c ∈ s, (edges c).card := by
    rw [← sum_const_nat (s := s) (m := 1) (f := fun _ => 1) (by simp) |>.trans (Nat.mul_one _)]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun c _ => Nat.sub_add_cancel (by have := live c; omega))
  have g : ∑ c ∈ s, (edges c).card + (edges z).card = degrees edges :=
    sum_erase_add _ _ (mem_univ _)
  have t : s.card + 1 = Fintype.card C := card_erase_add_one (mem_univ z)
  rw [card_univ] at a
  omega

omit [DecidableEq C] [DecidableEq E] [Fintype E] in
theorem total_lower (edges : C → Finset E) (m : ℕ) (h : ∀ c, m ≤ (edges c).card) :
    Fintype.card C * m ≤ degrees edges := by
  simpa [degrees] using sum_le_sum (s := univ) (fun c _ => h c)

omit [DecidableEq C] [DecidableEq E] [Fintype E] in
theorem every_two (edges : C → Finset E) (h : ∀ c, 2 ≤ (edges c).card)
    (eq : degrees edges = 2 * Fintype.card C) (c : C) : (edges c).card = 2 := by
  by_contra e
  have lt := sum_lt_sum (s := univ) (fun x _ => h x)
    ⟨c, mem_univ _, lt_of_le_of_ne (h c) (Ne.symm e)⟩
  simp only [sum_const, card_univ] at lt
  change Fintype.card C * 2 < _ at lt
  unfold degrees at eq
  omega

theorem Separates.cycle [Nonempty C] [Nonempty E] (h : Separates edges pat)
    (live : ∀ c, 2 ≤ (edges c).card)
    (more : ∀ e, 2 ≤ (incident edges e).card)
    (small : Fintype.card C ≤ 2 → Fintype.card E ≤ 2) :
    Cycle edges := by
  have a := total_lower edges 2 live
  have b := total_lower (incident edges) 2 more
  change _ ≤ ∑ e, (incident edges e).card at b
  rw [← double_count] at b
  obtain ⟨z,_,min⟩ := exists_min_image univ (fun c => (edges c).card) univ_nonempty
  have m := live z
  have ge := total_lower edges (edges z).card (fun c => min c (mem_univ _))
  have t := h.count live z (fun _ => ()) (by simp)
  have pos : 0 < (univ.image (fun _ : E => ())).card :=
    card_pos.mpr (univ_nonempty.image _)
  have d : degrees edges = 2 * Fintype.card C ∧ Fintype.card C = Fintype.card E := by
    by_cases l : Fintype.card C ≤ 2
    · have se := small l
      have sc : 2 ≤ Fintype.card C := by
        obtain ⟨e⟩ := ‹Nonempty E›
        exact (more e).trans (card_le_univ _)
      have pe : 2 ≤ Fintype.card E := m.trans (card_le_univ _)
      have upper : degrees edges ≤ Fintype.card C * 2 := by
        simpa [degrees] using sum_le_sum (s := univ)
          (fun c _ => (card_le_univ (edges c)).trans se)
      omega
    · have up : (edges z).card ≤ 2 := by
        by_contra n
        have p : 0 < (Fintype.card C - 2 : ℤ) * ((edges z).card - 2 : ℤ) :=
          mul_pos (by omega) (by omega)
        have g : (Fintype.card C : ℤ) * (edges z).card ≤ degrees edges := by exact_mod_cast ge
        have v : (degrees edges : ℤ) + 4 ≤ 2 * Fintype.card C + 2 * (edges z).card := by
          omega
        nlinarith
      omega
  exact ⟨d.2, every_two _ live d.1,
    every_two _ more (by
      change (∑ e, (incident edges e).card) = _
      rw [← double_count, d.1, d.2])⟩

theorem Separates.connected [DecidableEq A] (h : Separates edges pat)
    (cy : Cycle edges) (z : C) (mark : E → A)
    (stable : ∀ c, c ≠ z → ∀ e ∈ edges c, ∀ f ∈ edges c, mark e = mark f) (e f : E) :
    mark e = mark f := by
  have t := h.count (fun c => (cy.rows c).ge) z mark stable
  have d := total_lower edges 2 (fun c => (cy.rows c).ge)
  rw [cy.rows, ← cy.size] at t
  exact card_le_one.mp (show (univ.image mark).card ≤ 1 by omega)
    _ (mem_image_of_mem mark (mem_univ e)) _ (mem_image_of_mem mark (mem_univ f))

end NR15.Tier.Incidence
