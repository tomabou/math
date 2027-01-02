import NR15.Flag.Lane

/-! Every event points to its own stage. At a fixed stage the
inverted index recovers exactly the source used by that event. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

variable {z : Meta F} {kind : ℕ} {d : Mem F} {v : F}

def slice (z : Meta F) (kind L t i : ℕ) (d : Mem F) (v : F) :=
  let e := event z kind L t i
  if e.1 then e.2.2 * ask z kind (e.2.1 - width kind L * t) d v else 0

theorem local_key (u : (event z kind L t i).1) :
    ∃ k < width kind L, (event z kind L t i).2.1 = pack t (width kind L) k := by
  unfold event width at *
  split_ifs at * with e q
  · obtain ⟨_,_,w,_⟩ := of_decide_eq_true
      (show decide (orderHit z L i) = true from u)
    exact ⟨_,Ratio.compact w,rfl⟩
  · exact ⟨0,zero_lt_one,by simp [pivotEvent,pack]⟩
  exact ⟨0,zero_lt_one,by simp [priceEvent,pack]⟩

theorem legal (u : (event z kind L t i).1) (w : t < n) :
    (event z kind L t i).2.1 < width kind L * n := by
  obtain ⟨k,v,q⟩ := local_key u
  rw [q]; exact bound w v

theorem separate {y : Meta F} (u : (event z kind L a i).1) (w : (event y kind L b j).1)
    (q : (event z kind L a i).2.1 = (event y kind L b j).2.1) :
    a = b := by
  obtain ⟨i,v,f⟩ := local_key u
  obtain ⟨j,p,e⟩ := local_key w
  exact (unique v p (f.symm.trans (q.trans e))).1

theorem by_order : slice z 0 L t i d v =
    if orderHit z L i then weight z.1 i * d (wire z.1 (slot z.1 i)) else 0 := by
  simp only [slice,event,ite_true,orderEvent,decide_eq_true_eq,width,ask,pack,
    Nat.add_sub_cancel_left,show (0:ℕ) ≠ 1 from by decide,ite_false]
  split
  next u => rw [recover u.2.1]
  rfl

theorem by_price : slice z (k+2) L t i d v =
    if priceHit z k i ∧ z.1.2.2.1 i = which (count z) k + 1 then
      weight z.1 i * d (wire z.1 (which (count z) k)) else 0 := by
  simp only [slice,event,priceEvent,decide_eq_true_eq,width,ask,
    show k+2 ≠ 1 from by omega,show k+2 ≠ 0 from by omega,ite_false,Nat.add_sub_cancel]
  split_ifs <;> simp_all

theorem by_pivot : slice z 1 L t i d v =
    if rangeHit z i then -z.2.1 i * v else 0 := by
  simp [slice,event,pivotEvent,ask]

end NR15.Flag.Lane
