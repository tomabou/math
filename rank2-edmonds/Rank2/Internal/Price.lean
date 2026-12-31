import Rank2.Internal.Cost
import Rank2.Internal.Val

/-! Elementwise costs for scalar arithmetic, comparisons and scans. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cost
open Code Run

variable {A B D : Wire} {I K : Type} [Field K] [DecidableEq K]
    {x : A K} {w w' h h' : ℕ} {g : Gauge K}
    {p q : Code A Scalar} {u v : K}

theorem lit (g : Gauge K) (x : A K) (a : Bool) :
    Cost g (.lit a) x (if a then (1 : K) else 0) 1 2 := by
  have h : height g (if a then 1 else 0) ≤ 2 := by
    cases a
    · exact (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le
    · exact (Fits.one (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le
  exact ⟨⟨rfl,le_rfl,h⟩,h⟩

theorem op (o : Arith) (hp : Cost g p x u w h) (hq : Cost g q x v w' h') :
    Cost g (.op o p q) x (o.eval u v) (w+(w'+o.cost)) (h+h'+3) := by
  have hs := height_op (x := u) (y := v) (g := g) (b := h) (c := h') o hp.low hq.low
  exact ⟨op_meets o hp.run hq.run (by omega) (by omega) hs,hs⟩

theorem add (hp : Cost g p x u w h) (hq : Cost g q x v w' h') :
    Cost g (.add p q) x (u+v) (w+(w'+1)) (h+h'+3) := op .add hp hq
theorem sub (hp : Cost g p x u w h) (hq : Cost g q x v w' h') :
    Cost g (.sub p q) x (u-v) (w+(w'+1)) (h+h'+3) := op .sub hp hq
theorem mul (hp : Cost g p x u w h) (hq : Cost g q x v w' h') :
    Cost g (.mul p q) x (u*v) (w+(w'+1)) (h+h'+3) := op .mul hp hq
theorem divide (hp : Cost g p x u w h) (hq : Cost g q x v w' h') :
    Cost g (.divide p q) x (u/v) (w+(w'+2)) (h+h'+3) := by
  have he := op .div hp hq
  rw [show Arith.div.eval u v = u/v by by_cases h : v = 0 <;> simp [Arith.eval,h]] at he
  exact he

theorem test (hp : Cost g p x u w h) :
    Cost g (.isZero p) x (decide (u=0)) (w+1) h := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add_right hp.run.2.1 _,hp.run.2.2⟩

theorem sumList {f : I → Code A Scalar} {a : I → K} (l : List I)
    (hf : ∀ i, Cost g (f i) x (a i) w h) :
    Cost g (.sumList f l) x (l.map a).sum (l.length*(w+1)+1) (l.length*(h+3)+2) := by
  induction l with
  | nil => simpa [Code.sumList] using lit g x false
  | cons i l ih =>
    rw [Code.sumList,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    exact ((hf i).add ih).weaken (by omega) (by omega)

theorem sum [Fintype I] {f : I → Code A Scalar} {a : I → K}
    (hf : ∀ i, Cost g (f i) x (a i) w h) :
    Cost g (.sumF f) x (∑ i, a i) (Fintype.card I*(w+1)+1) (Fintype.card I*(h+3)+2) := by
  simpa [Code.sumF] using sumList Finset.univ.toList hf

theorem conjunction {p q : Code A Flag} {a b : Bool}
    (hp : Cost g p x a w h) (hq : Cost g q x b w' h') :
    Cost g (Frag.both p q) x (a && b) (w+(w'+2)) (max h h') := by
  have hh : Cost g (if a then q else .flag false) x (a && b) (w'+1) h' := by
    cases a
    · exact (flag g x false).weaken (by omega) (Nat.zero_le _)
    · simpa using hq.weaken (Nat.le_succ w') le_rfl
  exact (cond hp hh).weaken (by omega) le_rfl

theorem everyList {p : I → Code A Flag} {a : I → Bool} (l : List I)
    (hp : ∀ i, Cost g (p i) x (a i) w h) :
    Cost g (Frag.everyList p l) x (l.all a) (l.length*(w+2)+1) h := by
  induction l with
  | nil =>
    exact (flag g x true).weaken (by simp) (Nat.zero_le _)
  | cons i l ih =>
    rw [List.all_cons,Frag.everyList,List.length_cons,Nat.succ_mul]
    exact ((hp i).conjunction ih).weaken (by omega) (max_le le_rfl le_rfl)

theorem every [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {a : I → Bool}
    (hp : ∀ i, Cost g (p i) x (a i) w h) :
    ∃ f, Cost g (Frag.every p) x f (Fintype.card I*(w+2)+1) h ∧ (f = true ↔ ∀ i, a i = true) := by
  refine ⟨(Merge.Formula.indices I).all a,?_,by simp⟩
  simpa only [Frag.every,Online.size_indices] using
    everyList (Merge.Formula.indices I) hp

theorem select [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {a : I → Bool}
    {q : I → Code A B} {r : Code A B} {v : I → B K} {e : B K}
    (hp : ∀ i, Cost g (p i) x (a i) w h)
    (hq : ∀ i, a i = true → Cost g (q i) x (v i) w' h)
    (hr : Cost g r x e w' h) :
    ∃ y, Cost g (Frag.seek p q r) x y (Fintype.card I*(w+1)+w') h ∧
      ((∃ i, a i = true ∧ y = v i) ∨ ((∀ i, a i ≠ true) ∧ y = e)) := by
  have hv := Frag.seek_cost (p := p) (q := q) (r := r) (x := x) (h := height g)
    (w := w) (w' := w') (b := h)
    (fun i => by rw [(hp i).value]; exact (hp i).run)
    (fun i hi => by rw [(hp i).value] at hi; rw [(hq i hi).value]; exact (hq i hi).run)
    (by rw [hr.value]; exact hr.run)
  rcases Frag.seekList_found p q r x (Merge.Formula.indices I) with ⟨i,_,hi,he⟩ | ⟨hn,he⟩
  · rw [(hp i).value] at hi
    rw [(hq i hi).value] at he
    exact ⟨_,⟨hv,he.symm ▸ (hq i hi).low⟩,Or.inl ⟨i,hi,he⟩⟩
  · rw [hr.value] at he
    exact ⟨_,⟨hv,he.symm ▸ hr.low⟩,Or.inr ⟨fun i => by rw [← (hp i).value]; exact hn i (by simp),he⟩⟩

end Rank2.Internal.Cost
