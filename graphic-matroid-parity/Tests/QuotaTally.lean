import Tests.QuotaScalar

/-!
# Checking the constant part of the four-star bill

There are exactly nine backend calls on the branch taken by Algorithm 1.
Here we leave their bills as variables and evaluate all other costs.
-/

namespace GMP.FourStars

open GMP.Outer GMP.Execution

theorem reduction_price :
    (Reduction.ArrayCode.compress (31,data)).2 = 14826 := by
  have eq := Reduction.ArrayCode.Exact.compress_price G
  have inp : Reduction.ArrayCode.encode G = (31,data) := Endpoints.roundtrip _
  rw [inp,retained_all,active_all,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin] at eq
  exact eq

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem seed_price : (Greedy.routine.run (GMP.encode G)).2 = 2739 := by
  have inp : GMP.encode G = (31,data) := Endpoints.roundtrip _
  rw [inp]
  change (Greedy.run (31,data)).2 = 2739
  decide +kernel

def calls (p : Backend) (I J K : Labels) :=
  let s := board G (stage 0)
  let u := board G (stage 4)
  let table5 := fun T => (p.table.run (Capped.params 31 5,board G T)).2
  (p.table.run (Capped.params 31 3,s)).2 + (p.probe.run (3,s)).2 +
  table5 (stage 0) + table5 I + table5 J + table5 K + table5 (stage 4) +
  (p.probe.run (5,u)).2 + (p.next.run u).2

theorem originalCharge_eq (p : Backend) (I J K : Labels) :
    originalCharge p I J K = 19445 + calls p I J K := by
  simp only [originalCharge,QuotaCost.fee,calls,seed_price]
  omega

/-- Isolate all nine backend calls in the cost of the same
unrestricted program. The screen and suffix have different units. -/
theorem tally :
    ∃ (p : Backend) (q : GraphicCode) (w : ℕ), 0 < w ∧
      GMP.Solves (Capped.solver p) ∧ Installed p ∧ Uniform q ∧
      (∀ x, erase (q.base.eval x) = (Capped.solver p).run x ∧
        (q.eval x).2.length ≤ w*(q.base.eval x).2.length) ∧
      let x : GMP.Input := (31,data)
      ∃ I J K : Labels, CallPath p I J K ∧
      ∃ es, (Screen.compile q).Executes x (GMP.mask (stage 4),es) ∧
        es = ((Screen.front.eval x).2 ++ [.assign,.guard]) ++ (q.eval x).2 ∧
        let B := 19445 + calls p I J K
        erase (q.base.eval x) = (GMP.mask (stage 4),B) ∧
        3094 + B ≤ es.length ∧ es.length ≤ 3094 + w*B := by
  obtain ⟨p,q,w,pos,solved,method,all,same,I,J,K,steps,charge,path,len,lo,hi⟩ := complete
  refine ⟨p,q,w,pos,solved,method,all,same,I,J,K,steps,_,path,rfl,?_,?_⟩
  · rw [← originalCharge_eq]
    exact charge
  rw [List.length_append,len]
  rw [originalCharge_eq] at lo hi
  exact ⟨Nat.add_le_add_left lo _,Nat.add_le_add_left hi _⟩

#print axioms reduction_price
#print axioms seed_price
#print axioms tally

end GMP.FourStars
