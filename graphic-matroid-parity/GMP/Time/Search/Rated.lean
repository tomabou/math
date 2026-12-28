import GMP.Time.Search.Policy

/-!
# Cost and correctness of committing a selected key

Mutations pay out of the two independent reserves. On a hit the
calendar is left untouched and only a fixed stopping cost is added.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} {n m k budget : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {q : Station Z} {R : Station Z → ℕ}
    {I : Station Z → Prop} {u : Core.Outcome n m} {w : Body n m}
    {f : Chart n m} {p : Change.Core} {b : Order} {fee : ℕ}

def rated (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (I : Station Z → Prop)
    (R : Station Z → ℕ) (q : Station Z) (u : Core.Outcome n m)
    (z : Run (Marked (Station Z) (Node n m))) : Prop :=
  observe (Station.view G s) (Device.decode z.1) = u ∧ I z.1.1 ∧
    if z.1.2.1 then z.2 + z.1.1.price G s R ≤ q.price G s R + 42 else
      z.2 + 390 + z.1.1.price G s R ≤ q.price G s R

namespace Dock

variable (P : Dock K Z X)

def applyStep (n m : ℕ) (q : Station Z) (v : Run Core.Return) :
    Run (Marked (Station Z) (Node n m)) :=
  let z := P.commit ((q.round,q.2),v.1)
  (marked (Names.decode n m) z.1,v.2+z.2+1)

def entered (k : ℕ) (q : Station Z) (p : Change.Core) (b : Order) :=
  P.enter.run (((k,p),q.2),b)

private theorem balance {a b x y i j : ℕ} (h : a+y ≤ x) (g : b+400+j ≤ i) :
    a+(b+0+1+1)+1+390+(y+j) ≤ x+i := by omega

theorem apply_good {g : Chart n m} (clock : q.round = k)
    (new : p.Ready G s w g)
    (paid : fee + p.credit G s ≤ q.core.credit G s)
    (same : (P.entered k q p b).1.1 = (k,p))
    (ok : I (P.entered k q p b).1)
    (bill : (P.entered k q p b).2 + 400 + R (P.entered k q p b).1 ≤ R q) :
    rated G s I R q (.done w) (P.applyStep n m q (((b,p),Core.go),fee)) := by
  have eq : (P.entered k q p b).1.core = p := congrArg Prod.snd same
  simp only [rated,applyStep,commit,clock,Core.go,branch,ret,Bool.false_eq_true,ite_false,
    Cost.bind,Cost.frame,marked,endpoint,Device.decode,observe,Station.view,Station.price]
  unfold entered at eq ok bill
  simp only [eq,Nat.zero_add]
  exact ⟨congrArg Result.done new.journal,ok,balance paid bill⟩

theorem apply_stop (x y : Node n m) (k : ℕ) (G : Instance (Fin n) (Fin m))
    (s : UMP.Selection m) (R : Station Z → ℕ) (ok : I q) (bill : fee ≤ 40) :
    rated G s I R q (.hit (q.view G s) k x y)
      (P.applyStep n m q ((((Core.emptyPlan,#[]),q.core),true,k,num x,num y),fee)) := by
  simp only [rated,applyStep,commit,branch,ret,ite_true,marked,endpoint,Device.decode,
    observe,decode_num]
  refine ⟨trivial,ok,?_⟩
  change fee + (0+0+1)+1 + q.price G s R ≤ _
  omega

end Dock
end GMP.Search.Schedule
