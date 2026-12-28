import GMP.Queries.Epoch.Factors

/-!
# One recursion step in the total-work bound
-/

namespace GMP.Queries.Epoch

open Stack

variable {q : Quote} {l : Layout} {p : Ledger} {B T y : ℕ}

theorem Compact.debit (r : Compact p B l.A T y) (v : Fits q l p B T) (i : ℕ) :
    Bridge.debit q.a (q.rate l.E.h) (p.bill i).update (p.fund l.W i)+9 ≤
      l.A*q.unit l.E.h y := by
  have m := Nat.mul_le_mul (v.nested.bound i) r.load
  exact Anchor.plus v.nested.fan
    (Anchor.scale_debit v.nested.fan _ _ (r.touch i) m) 9

theorem Compact.span (r : Compact p B l.A T y) (v : Fits q l p B T) :
    ((q.design l y).layer p).total T ≤ B*q.span l.E.h y := by
  have day := (Nat.mul_le_mul_left T (daily_le q l y)).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ v.now :
      T*((l.now+1)*q.daily l.E.h) ≤ B*q.daily l.E.h)
  have event := (Nat.mul_le_mul_left (T/l.W) (periodic_le q l y)).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ v.old :
      (T/l.W)*((l.old+1)*q.periodic l.E.h y) ≤ B*q.periodic l.E.h y)
  have marks : (T/p.width)*((q.design l y).marks*p.cash) ≤ B*(2^q.a*y) := by
    calc
      _ = ((T/p.width)*(l.E.N*l.E.F))*(2^q.a*p.cash) := by
        simp only [Quote.design,Design.marks,Bridge.Config.limit,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul v.copies (Nat.mul_le_mul_left _ r.load)
  have i := r.toRegular.total (D := q.design l y) v.nested T
  rw [Quote.span,Nat.mul_add,Nat.mul_add B (_+_),Nat.mul_add B (q.daily _)]
  exact i.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add day event) r.all) marks)

theorem Compact.layer (r : Compact p B l.A T y) (v : Fits q l p B T) :
    Compact ((q.design l y).layer p) B l.A T (q.ceiling l.E.h y) := by
  let h := l.E.h
  have a : q.storage h y ≤ q.ceiling h y := by unfold Quote.ceiling; omega
  have b : q.cash h y ≤ q.ceiling h y := by unfold Quote.ceiling; omega
  have c : q.change h y ≤ q.ceiling h y := by unfold Quote.ceiling; omega
  have d : q.query h y ≤ q.ceiling h y := by unfold Quote.ceiling; omega
  have e : q.span h y ≤ q.ceiling h y := by unfold Quote.ceiling; omega
  refine ⟨r.toRegular.layer v.nested.parent,?_,?_,?_,?_,(r.span v).trans (Nat.mul_le_mul_left _ e)⟩
  · intro i
    have k := r.start i
    refine le_trans ?_ ((v.storage y).2.2.trans (Nat.mul_le_mul_left _ a))
    change initial l.E q.a (q.pay h) (p.bill i).reserve (q.rate h) ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left k _) _) _
  · rw [cash_layer]
    exact b
  · intro i
    refine le_trans ?_ (Nat.mul_le_mul_left _ c)
    have z := Anchor.plus v.nested.fan (r.debit v i) 13
    rw [Nat.add_assoc _ 9 13] at z
    exact z
  · intro i
    refine le_trans ?_ d
    change Bridge.queryCost q.a (q.rate h) (q.pay h) (p.bill i).ask ≤ _
    have z := r.ask i
    unfold Quote.query Bridge.queryCost
    omega

end GMP.Queries.Epoch
