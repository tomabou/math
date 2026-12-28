import GMP.Panels.Retry

/-!
# Total evaluation of a short-regime query

The loop terminates after at most three times the global capacity
plus one attempt. Its price is amortized over actual restarts.
-/

namespace GMP.Panels.Short.Protocol

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {q : Directory S}
  {L : Guide B} {C : Catalog q n} {H : Tools S} {I : Inspect S}
  (P : Protocol L C H I)
  {u : Front (Fin n)} {i j : Fin n} {s : Desk S} {a : Buffer}

theorem begin (fit : Fits C u s) (acc : B.Accurate u)
    (reach : B.Reach i j) (req : u.Request i j) (room : B.level i < a.size) :
    P.Result i j a.size (P.rank u s) (fund C u s + (P.unit+13)*(B.level i+1))
      (round q H I ((s,a),B.level i,i.val,j.val)) := by
  have first : Mission L u (a.setIfInBounds (B.level i) (i.val,j.val)) i j i j (true,none) :=
    .main (.start reach req (by simp [room]))
  have r := P.run_result fit acc first (by simp) (B.level i) 0 rfl
  rw [Array.size_setIfInBounds] at r
  exact r

theorem retry (fit : Fits C u s) (acc : B.Accurate u) (reach : B.Reach i j)
    (room : B.level i < a.size) (bound : (P.unit+13)*(B.level i+1) ≤ C.price)
    (fuel index : ℕ) (fuelEnough : P.rank u s < fuel) :
    let z := continueFrom q H I (s,a) (B.level i,i.val,j.val) fuel index
    ∃ v, Fits C v z.1.2.1.1 ∧ B.Accurate v ∧ z.1.2.1.2.size = a.size ∧
    Reports B i j z.1.2.1.2 z.1.2.2 ∧
    z.2 + fund C v z.1.2.1.1 ≤ fund C u s + C.price + 18 := by
  induction fuel generalizing s u a index with
  | zero => omega
  | succ fuel ih =>
    by_cases req : u.Request i j
    · obtain ⟨v,ok,valid,len,out,cost⟩ := P.begin fit acc reach req room
      cases flag : (round q H I ((s,a),B.level i,i.val,j.val)).1.1.1.2.1 with
      | true =>
        simp only [flag,ite_true,add_zero] at out cost
        rw [found q H I a (B.level i) fuel index fit.roster req flag]
        exact ⟨v,ok,valid,len,out,by dsimp only; omega⟩
      | false =>
        simp only [flag,Bool.false_eq_true,ite_false] at out cost
        have room' := Nat.lt_of_lt_of_eq room len.symm
        obtain ⟨v',ok',valid',len',report,charge⟩ :=
          ih ok valid room' (index+1) (by omega)
        rw [interrupted q H I a (B.level i) fuel index fit.roster req flag]
        exact ⟨v',ok',valid',len'.trans len,report,by dsimp only; omega⟩
    · rw [no_request q H I a (B.level i) fuel index fit.roster req]
      exact ⟨u,fit,acc,rfl,acc.not_possible req,by dsimp only; omega⟩

theorem ask_spec (fit : Fits C u s) (acc : B.Accurate u) (reach : B.Reach i j)
    (room : B.level i < a.size) (bound : (P.unit+13)*(B.level i+1) ≤ C.price) :
    let z := Short.ask q H I ((s,a),B.level i,i.val,j.val)
    ∃ v, Fits C v z.1.1.1 ∧ B.Accurate v ∧ z.1.1.2.size = a.size ∧
    Reports B i j z.1.1.2 z.1.2 ∧ z.2 + fund C v z.1.1.1 ≤ fund C u s + (rate C + 22) := by
  have size : n ≤ s.2.1.size := by
    let last : Fin n := ⟨n-1,by have := i.isLt; omega⟩
    obtain ⟨_,entry⟩ := fit.roster.find last
    have step : n-1 < s.2.1.size := (Array.getElem?_eq_some_iff.mp entry).choose
    omega
  have rank := P.rank_le fit
  obtain ⟨v,ok,good,len,out,cost⟩ :=
    P.retry fit acc reach room bound (3*s.2.1.size+1) 0 (by omega)
  rw [ask_eq]
  refine ⟨v,ok,good,len,out,?_⟩
  dsimp only [rate]
  omega

end GMP.Panels.Short.Protocol
