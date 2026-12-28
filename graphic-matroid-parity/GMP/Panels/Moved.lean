import GMP.Panels.Shift

/-!
# Executing the numerical advances

All winning contacts have already been realized in the stack.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n h i cap : ℕ} {q : Directory S}
  {b : Book} {p : Positions (Fin n)} {a : Buffer}
  {C C' : Catalog q n} {v : Front (Fin n)} {s : S} {desk : Desk S}

theorem Moves.run (ok : Moves C C' v b p h cap) (read : Holds a p h)
    (valid : C.valid v s) (le : i ≤ h) :
    let r := advance q (i,(a,b),s)
    r.1.1 = (a,b) ∧ ok.valid i r.1.2 ∧ r.2 + ok.credit i r.1.2 ≤
      C.credit v s + (∑ j ∈ Finset.range i, ok.fee j) + 37*i + 1 := by
  induction i with
  | zero =>
    obtain ⟨start,cost⟩ := ok.beginAt s valid
    simp only [advance,bounded,Cost.loop,loopFrom,Finset.range_zero,Finset.sum_empty]
    exact ⟨trivial,start,by omega⟩
  | succ i ih =>
    obtain ⟨e,good,pay⟩ := ih (Nat.le_of_succ_le le)
    have et : (advance q (i,(a,b),s)).1 = ((a,b),(advance q (i,(a,b),s)).1.2) :=
      Prod.ext e rfl
    obtain ⟨next,bound⟩ := ok.step i le _ good
    simp only [advance,bounded] at et good pay next bound ⊢
    rw [loop_succ,Finset.sum_range_succ]
    dsimp only
    rw [et,shift_eq q b read le]
    exact ⟨rfl,next,by dsimp only; omega⟩

theorem Moves.advance (ok : Moves C C' v b p h cap) (read : Holds a p h)
    (fit : Fits C v desk) (eq : C'.level = C.level) (price : C'.price = C.price) :
    let r := Commit.advance q (h,(a,b),desk.1)
    r.1.1 = (a,b) ∧ Fits C' v (r.1.2,desk.2) ∧
    r.2 + fund C' v (r.1.2,desk.2) ≤ fund C v desk + cap + 37*h + 1 := by
  obtain ⟨same,good,pay⟩ := ok.run read fit.service le_rfl
  obtain ⟨done,spent⟩ := ok.endAt _ good
  refine ⟨same,⟨fit.roster,done,by rw [eq]; exact fit.same⟩,?_⟩
  have := ok.amount
  simp only [fund,potential,Colors.reserve,rate,price]
  omega

end GMP.Panels.Commit
