import GMP.Near.Bins.Wire

/-!
# Routing to the selected bins
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

variable {E : Type} {x : Epoch}

structure Routed (R : Rule x) (q : Queue) (r : Prefix.Links) : Prop where
  size : r.size = capacity R
  linked : ∀ i, i < capacity R → Linked R q i (load r i)

variable {R : Rule x} {q : Queue} {r : Prefix.Links} {C l t : ℕ} {d : Prefix.Directory}

theorem Routed.at_slot (h : Routed R q r) (hl : l < R.copies) (ht : t < slots x) :
    Link R l (locate q t).1 (load r (join (slots x) l t)) := by
  have pos := (Nat.zero_le _).trans_lt ht
  have g := h.linked _ (join_lt hl ht)
  simpa only [Linked,join,Nat.mul_comm l,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt ht] using g

theorem Routed.points (h : Routed R q r) (f : Inner x.1 d) (S : Snapshot E) (A : ℕ) :
    Prefix.Points ((pool x S).layer d A) r := by
  intro i hi
  have bound := (h.linked i (hi.trans_eq h.size)).1
  exact bound.trans_eq f.size.symm

theorem links_spec (g : Gate E) :
    ∃ B, ∀ (x : Epoch) (R : Rule x) (q : Queue) (S : Snapshot E) C e,
      Correct x → Queued x q → Testing R S g C → S.valid e →
      let z := links g ((x,q,R.copies),e)
      Routed R q z.1 ∧ z.2 ≤ B+capacity R*(B+C) := by
  obtain ⟨M,cost⟩ := issueFormula.bounded
  obtain ⟨L,run⟩ := many_spec (amountFormula E) (wire g)
  refine ⟨L+M+11,?_⟩
  intro x R q S C e ok ready test valid
  have sz : amount ((x,q,R.copies),e) = capacity R := by rw [amount,capacity,ready.size]
  have item := wire_spec cost ok ready test valid
  obtain ⟨len,all,time⟩ := run ((x,q,R.copies),e) (Linked R q) (M+C+4)
    (fun k hk => item k (hk.trans_eq sz))
  rw [sz] at len all time
  have le := Nat.mul_le_mul_left (capacity R) (show M+C+4+7 ≤ L+M+11+C by omega)
  exact ⟨⟨len,all⟩,by unfold links; omega⟩

end GMP.Near.Bins
