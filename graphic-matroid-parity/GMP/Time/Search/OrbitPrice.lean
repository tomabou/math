import GMP.Time.Search.OrbitCredit
import GMP.Time.Search.MiniVisits

/-!
# Combining checked pseudocode and the amortized reservation bound
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

variable {b : System} {e : Control} {z : Ledger} {s : Phase}

theorem settle_price (g : b.Displays e) (h : s.Shows b.k z) (a : Paid b s.equiv s.issued)
    (C : Rel) (rate : ℕ) :
    ∃ z' l t d, settle (e,z) = (((e,z'),l),d) ∧ t.Shows b.k z' ∧
      Phase.History b s l.toList t ∧ Paid b t.equiv t.issued ∧
      d + rate*l.size + (226+rate)*credit b.k t.equiv C t.issued ≤
        235 + (226+rate)*credit b.k s.equiv C s.issued := by
  obtain ⟨m,l,t,d,r,q,v,c⟩ := settle_spec g h
  have w := credit_history v a C
  rw [Array.length_toList] at w
  have u := Nat.mul_le_mul_left (226+rate) w
  rw [Nat.mul_add,Nat.add_mul 226 rate l.size] at u
  refine ⟨m,l,t,d,r,q,v,a.history v,?_⟩
  rw [Nat.mul_succ] at c
  omega

theorem turn_price {x : Turn.State} {m : Turn.Parts} (g : b.Displays e)
    (h : Turn.Valid b.k m x) (I : Rel) (rate : ℕ) :
    ∃ m' l y d, Turn.run (e,m) = (((e,m'),l),d) ∧ Turn.Valid b.k m' y ∧
      Turn.History b x l.toList y ∧
      d + rate*l.size + (226+rate)*credit b.k y.work y.scan I ≤
        205 + (226+rate)*credit b.k x.work x.scan I := by
  obtain ⟨m',l,y,d,r,q,v,c⟩ := Turn.run_spec g h
  have w := credit_turn v h.scan h.work I
  rw [Array.length_toList] at w
  have u := Nat.mul_le_mul_left (226+rate) w
  rw [Nat.mul_add,Nat.add_mul 226 rate l.size] at u
  refine ⟨m',l,y,d,r,q,v,?_⟩
  rw [Nat.mul_succ] at c
  omega

end GMP.Search.Orbit

