import GMP.Near.Tiny.Bank

/-!
# Paying for an owner query by one local potential difference
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Reduction.ArrayCode Finset

variable {E : Type} {S : Bins.Snapshot E} {d : Shape} {L : Short.Library}
    {w : Words} {u s C F t : ℕ}

theorem Valid.charge (h : Valid d L S w) (hu : u < L.1.size)
    (bill : t+C*(point d L u).debt s ≤ C*due d L w u+F) :
    t+bank d L C (Cost.write w u s).1 ≤ bank d L C w+F := by
  let a := Finset.range L.1.size
  have m : u ∈ a := mem_range.mpr hu
  let w' := w.setIfInBounds u s
  have same : ∑ i ∈ a.erase u, due d L w' i = ∑ i ∈ a.erase u, due d L w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have ne := (Finset.ne_of_mem_erase hi).symm
    dsimp only [w']
    rw [due,load_write _ _ _ _ (hu.trans_eq h.size.symm),ite_eq_right ne]
    rfl
  have at_u : due d L w' u = (point d L u).debt s := by
    dsimp only [w']
    rw [due,load_write _ _ _ _ (hu.trans_eq h.size.symm),ite_eq_left rfl]
  change t+C*(∑ i ∈ a, due d L w' i) ≤ C*(∑ i ∈ a, due d L w i)+F
  rw [← add_sum_erase _ _ m,← add_sum_erase a (due d L w) m,same,at_u,
    Nat.mul_add,Nat.mul_add]
  omega

variable {k : ℕ} {rev : Bool} {b : Bins.Access E} {v : Incoming E}

def simulate (k : ℕ) (rev : Bool) (b : Bins.Access E) (v : Incoming E) (w : Words) :=
  loop b (page k rev v,load w (owner v),0)

theorem one_eq (k : ℕ) (rev : Bool) (b : Bins.Access E) (v : Incoming E) (w : Words) :
    let z := simulate k rev b v w
    runOne k rev b (v,w) =
      (((Cost.write w (owner v) z.1.1).1,z.1.2),z.2+((pageFormula k rev E).run v).2+5) := by
  simp only [simulate,runOne,runPage,Cost.bind,readState,Cost.read,saveState,
    Cost.write,(pageFormula k rev E).value,page,load]
  have price (a b : ℕ) : a+(1+(b+1+1)+1)+1 = b+a+5 := by omega
  exact Prod.ext rfl (price _ _)

end GMP.Near.Tiny
