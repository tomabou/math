import NR53.BundleListCore

/-! For disjoint, nonempty blocks the sum of their lengths is precisely the length of the expanded list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Finset Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m : ℕ} {x : I → X} {d e : Ids} {b : Index} {q : Mem Bool}
  {s t : Shelf} {y z : Sides} {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {a : Data F} {u : Bool}

structure Separated (b : Index) (d : Ids) : Prop where
  unique : Simple d
  lists : ∀ i, occurs d i → Simple (b i).1
  present : ∀ i, occurs d i → 0 < (b i).1.1
  separate : ∀ i j, occurs d i → occurs d j → ∀ k, hit (b i) k → hit (b j) k → i = j

theorem Separated.less (h : Separated b d) (u : Simple e)
    (l : ∀ i, occurs e i → occurs d i) : Separated b e :=
  ⟨u,fun i m => h.lists _ (l i m),fun i m => h.present _ (l i m),
    fun i j a c => h.separate i j (l i a) (l j c)⟩

theorem Separated.trim (h : Separated b d) (q : Mem Bool) :
    Separated b (gather q blank d).1 :=
  h.less (gather_spec _ blank_exact _).1.1 (fun _ a => ((clear_gather ..).mp a).1)

theorem Separated.prev (h : Separated b (n+1,v)) : Separated b (n,v) :=
  h.less h.unique.prev (by rintro _ ⟨i,a,c⟩;exact ⟨i,Nat.lt_succ_of_lt a,c⟩)

theorem Separated.size (h : Separated b d) :
    (expand b d).1.1 = NR53.Tape.expense d (fun i => (b i).1.1) := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero => simp [expand,NR53.Tape.fold,scan,blank,NR53.Tape.expense]
  | succ l ih =>
    have r : occurs (l+1,f) (f l) := ⟨l,lt_add_one _,rfl⟩
    have o : ∀ i, occurs (b (f l)).1 i → ¬hit (expand b (l,f)) i := by
      intro i t y
      obtain ⟨j,p,a⟩ := (expand_hit ..).mp y
      have c : occurs (l+1,f) j := by
        obtain ⟨m,v,w⟩ := p
        exact ⟨m,Nat.lt_succ_of_lt v,w⟩
      have e := h.separate j _ c r _ a t
      exact h.unique.fresh (e ▸ p)
    change (full (expand b (l,f)) (b (f l)).1).1.1 = _
    rw [full_size (expand_exact ..) (h.lists _ r) o,ih h.prev]
    simp only [NR53.Tape.expense,sum_range_succ]

theorem Separated.le (h : Separated b d) : d.1 ≤ (expand b d).1.1 := by
  rw [h.size]
  calc
    _ = ∑ _ ∈ range d.1, (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun i t => h.present _ ⟨i,mem_range.mp t,rfl⟩

/-! Read one representative and each member of each retained block. The program performs two nested loops. -/
def listCost (b : Index) (d : Ids) :=
  NR53.Tape.expense d (fun i => (b i).1.1 + 1)

theorem listCost_eq (h : Separated b d) :
    listCost b d = (expand b d).1.1 + d.1 := by
  rw [h.size]
  simp [listCost,NR53.Tape.expense,sum_add_distrib]

theorem paid_expand (a : Paid F x B T) (r : Paid F x D T) (h : Budget T)
    (v : ∀ i, (listCost (B i) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => expand (B i) (D i)) T := by
  apply (a.pair r).seq
  refine NR53.Tape.amortized_fold (f:=fun i s j => full s (B i j).1)
    (U:=fun i j => (B i j).1.1+1) h (by intros;omega) Paid.input.snd
    (fixed_blank.paid _ h) v ?_
  let J := I × Shelf × ℕ
  let p := fun j : J => ((B j.1,D j.1),j.2.1,j.2.2)
  let w := fun j : J => (((B j.1 j.2.2).1.1+1:ℕ):ℝ)
  have e : Budget w := fun j => by simp [w]
  have y := Paid.input (F:=F) (a:=p) (T:=w)
  have m : Paid F p (fun j => B j.1 j.2.2) w :=
    (y.fst.fst.pair y.snd.snd).thenFixed (Fixed.left.get Fixed.right) e
  exact paid_gather (V:=fun _ => 1) (f:=fun _ _ => true) y.snd.fst m.fst e
    (fun _ => le_rfl) (fun _ => by simp) ((Fixed.bit true).paid _ (fun _ => le_rfl))

end NR53.Reserve.Bundle
