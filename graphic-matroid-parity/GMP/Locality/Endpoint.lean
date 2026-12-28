import GMP.Locality.Vector
import GMP.Execution.Physical

/-!
# The input array fixes the returned Boolean array at few positions

The output array is fully observed. For the input we permit variation
outside a subset of the original endpoint slots, simultaneously in
any number of slots. No validity hypothesis on either array is needed.
-/

namespace GMP.Execution.Locality

open Ownership

variable {F : Type}

private def flags (F : Type) : Visible F
  | _, .bit => True
  | _, _ => False

private theorem mask_eq {u v : Array Bool} {s : Finset ℕ}
    (h : Agree (flags F) s (.table .bit) u v) : u = v := by
  refine Array.ext h.size ?_
  intro i p q
  exact h.2 _ (.inr trivial) p q

variable [Field F] [DecidableEq F]

theorem endpoint {p : Code F (ℕ × Array ℕ) (Array Bool)}
    (typed : Typed p (.pair .index (.table .index)) (.table .bit)) (n : ℕ) (a : Array ℕ) :
    ∃ s : Finset ℕ, s.card ≤ (p.eval (n,a)).2.count .load ∧
      (∀ i ∈ s, i < a.size) ∧
      ∀ b : Array ℕ, a.size = b.size → (∀ i ∈ s, a[i]? = b[i]?) →
        p.eval (n,a) = p.eval (n,b) := by
  obtain ⟨v,sz,ok⟩ := program (flags F) typed (n,a)
  refine ⟨v.filter (· < a.size),(Finset.card_filter_le _ _).trans sz,
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro b size same
  have cells : Agree (flags F) v (.table .index) a b := by
    apply rows (fun h => h) size
    intro i hi
    by_cases e : i < a.size
    · exact same i (Finset.mem_filter.mpr ⟨hi,e⟩)
    have ha := Nat.le_of_not_lt e
    rw [Array.getElem?_eq_none ha,Array.getElem?_eq_none (size.symm.trans_le ha)]
  have r := ok v (fun _ h => h) (n,b) ⟨rfl,cells⟩
  exact Prod.ext (mask_eq r.1) r.2

/-- A statement in terms of the physical scalar execution. -/
theorem physical {p : Code F (ℕ × Array ℕ) (Array Bool)}
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    {n : ℕ} {a : Array ℕ} {z : Log (Array Bool)} (run : p.Executes (n,a) z) :
    ∃ s : Finset ℕ, s.card ≤ z.2.count .load ∧ (∀ i ∈ s, i < a.size) ∧
      ∀ b : Array ℕ, a.size = b.size → (∀ i ∈ s, a[i]? = b[i]?) → p.Executes (n,b) z := by
  have same := (p.executes_iff _ _).mp run
  subst z
  obtain ⟨s,sz,valid,ok⟩ := endpoint typed n a
  exact ⟨s,sz,valid,fun b size hit => (p.executes_iff _ _).mpr (ok b size hit).symm⟩

end GMP.Execution.Locality
