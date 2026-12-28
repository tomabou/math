import GMP.Panels.Until

/-!
# A checked query on a reusable stack

No success allowance is spent when the top pair is rejected. The
potential bounds the total contribution of retries across all calls.
The query does not inspect the cost accumulated by the program.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

variable {S : Type} {n : ℕ} {D : Service S} {C : Catalog D.directory n}
  {B : Board (Fin n)} {u : Front (Fin n)} {s : Desk S} {a : Buffer}
  {i j : Fin n}

def limit (s : Desk S) (h : ℕ) := 4 * s.2.1.size + h + 1

theorem enough (rep : Rep u s.2) (h : ℕ) : 2*u.mass + h < limit s h := by
  have bound := u.mass_le
  rw [Fintype.card_fin] at bound
  unfold limit
  by_cases empty : n = 0
  · omega
  let last : Fin n := ⟨n-1,by omega⟩
  obtain ⟨_,entry⟩ := rep.find last
  have ok : n-1 < s.2.1.size := (Array.getElem?_eq_some_iff.mp entry).choose
  omega

theorem ask_no (D : Service S) (h : ℕ) (rep : Rep u s.2) (skip : ¬ u.Request i j) :
    ask D ((s,a),h,i.val,j.val) = (((s,a),false),12) := by
  have test := mt (rep.test i j).mp skip
  simp only [ask,branch,test,Bool.false_eq_true,ite_false,test_cost,ret]

theorem ask_yes (D : Service S) (h : ℕ) (rep : Rep u s.2) (req : u.Request i j) :
    let f := limit s h
    let z := span D h f h s (a.setIfInBounds h (i.val,j.val)) f 0
    ask D ((s,a),h,i.val,j.val) = (((z.1.1.2,z.1.2),z.1.1.1.2),z.2+22) := by
  have test := (rep.test i j).mpr req
  simp only [ask,branch,test,ite_true,test_cost,Cost.bind,size,mul,add,edit,write,
    descend,repeatUntil,span,limit,cursor]
  congr 1
  omega

def Answer (B : Board (Fin n)) (C : Catalog D.directory n) (u : Front (Fin n))
    (i j : Fin n) (s : Desk S) (a : Buffer) (z : Run (Work S × Bool)) : Prop :=
  ∃ v, Fits C v z.1.1.1 ∧ B.Accurate v ∧ z.1.1.2.size = a.size ∧
    Reports B i j z.1.1.2 z.1.2 ∧
    z.2 + fund C v z.1.1.1 ≤ fund C u s + (rate C + 22) +
      if z.1.2 then rate C * B.level i else 0

theorem ask_spec (svc : Supports D B C) (fit : Fits C u s) (acc : B.Accurate u)
    (root : B.Reach i j) (space : B.level i < a.size) :
    Answer B C u i j s a (ask D ((s,a),B.level i,i.val,j.val)) := by
  by_cases req : u.Request i j
  · let h := B.level i
    let f := limit s h
    let init := a.setIfInBounds h (i.val,j.val)
    have first : Ladder B u init i j i j := .start root req (by simp [init,h,space])
    obtain ⟨v,ok,final,len,report,cost⟩ :=
      span_correct svc fit acc first f f 0 (enough fit.roster _)
    have same : init.size = a.size := Array.size_setIfInBounds
    rw [ask_yes D _ fit.roster req]
    refine ⟨v,ok,final,len.trans same,report,?_⟩
    let z := span D h f h s init f 0
    change z.2 + 22 + fund C v z.1.1.2 ≤ fund C u s + (rate C + 22) +
      if z.1.1.1.2 then rate C * h else 0
    change z.2 + meter C v z.1.1.2 (if z.1.1.1.2 then 0 else h) ≤
      meter C u s h + rate C at cost
    cases e : z.1.1.1.2 <;> simp [meter,e] at cost ⊢ <;> omega
  · rw [ask_no D _ fit.roster req]
    exact ⟨u,fit,acc,rfl,acc.not_possible req,by dsimp only; omega⟩

theorem fund_le (C : Catalog D.directory n) (u : Front (Fin n)) (s : Desk S) :
    fund C u s ≤ C.credit u s.1 +
      (5*(n*n.log2) + (C.price+9)*n) + rate C*(4*n) := by
  have cap := u.mass_le
  rw [Fintype.card_fin] at cap
  exact Nat.add_le_add (Nat.add_le_add_left (reserve_le C u) _)
    (Nat.mul_le_mul_left _ (by omega))

end GMP.Panels.Stack
