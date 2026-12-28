import GMP.Time.Search.MiniBase

/-!
# Preparing a Boolean product by individual scalar tests
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Product := Data × ℕ × ℕ × Bool

def hit (z : ℕ × Product) : Run Bool :=
  let v := z.2
  Cost.bind (lin (v.1.1,v.2.1,z.1)) fun i =>
  Cost.bind (lin (v.1.1,z.1,v.2.2.1)) fun j =>
  Cost.bind (bit (v.1.2.1,i)) fun a =>
  Cost.bind (bit (v.1.2.2,j)) fun b => Cost.conj a b

def addHit (z : ℕ × Product) : Run Product :=
  Cost.bind (hit z) fun x =>
  Cost.bind (Cost.disj z.2.2.2.2 x) fun f =>
  ret (z.2.1,z.2.2.1,z.2.2.2.1,f)

def sweep (z : Product) := Cost.loop z.1.1 (fun t x => addHit (t,x)) z

def product (z : Test) : Run Bool :=
  Cost.bind (xy (z.1.1,z.2)) fun q =>
  Cost.bind (sweep (z.1,q.1,q.2,false)) fun r =>
  ret r.2.2.2

theorem hit_checked : Checked Bit hit := by certify_cost [lin_expr,bit_checked]
theorem addHit_checked : Checked Bit addHit := by certify_cost [hit_checked]
theorem sweep_checked : Checked Bit sweep := by certify_cost [addHit_checked]
theorem product_checked : Checked Bit product := by certify_cost [xy_expr,sweep_checked]

def event (k a b i j t : ℕ) :=
  a.testBit (cell k i t) && b.testBit (cell k t j)

variable {k i j t : ℕ}

theorem addHit_eq (a b i j t k : ℕ) (w : Bool) :
    addHit (t,(k,a,b),i,j,w) =
      (((k,a,b),i,j,w || event k a b i j t),24+4*cell k i t+4*cell k t j) := by
  simp only [addHit,hit,Cost.bind,lin_eq,bit_eq,Cost.conj,Cost.disj,ret,event,Prod.mk.injEq,true_and]
  omega

theorem sweep_loop (a b : ℕ) (hi : i < k) (hj : j < k) (n : ℕ) (hn : n ≤ k) :
    ∃ f d, Cost.loop n (fun t x => addHit (t,x)) ((k,a,b),i,j,false) =
      (((k,a,b),i,j,f),d) ∧ (f = true ↔ chain n (denotes k a) (denotes k b) i j) ∧
      d ≤ 1+n*subfee k := by
  induction n with
  | zero => exact ⟨false,1,rfl,by simp [chain],by simp⟩
  | succ n ih =>
    obtain ⟨f,d,r,e,bound⟩ := ih (by omega)
    refine ⟨f || event k a b i j n,d+(24+4*cell k i n+4*cell k n j)+2,?_,?_,?_⟩
    · rw [Cost.loop_succ]
      simp only [r,addHit_eq]
    · rw [Bool.or_eq_true,e,event,Bool.and_eq_true]
      constructor
      · rintro (⟨t,lt,h⟩|h)
        · exact ⟨t,by omega,h⟩
        exact ⟨n,by omega,h⟩
      rintro ⟨t,lt,h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
      · exact .inl ⟨t,l,h⟩
      exact .inr h
    have x := cell_lt hi hn
    have y := cell_lt hn hj
    rw [Nat.succ_mul n (subfee k)]
    unfold subfee at *
    omega

theorem product_works (k a b : ℕ) :
    Works product k a b (chain k (denotes k a) (denotes k b)) := by
  intro t ht
  obtain ⟨i,j,_⟩ := coordinates ht
  obtain ⟨f,d,r,e,bound⟩ := sweep_loop a b i j k le_rfl
  simp only [product,Cost.bind,xy_eq,sweep,r,ret,flatten]
  exact ⟨e,by have : 40 ≤ subfee k := Nat.le_add_right _ _; unfold fee; omega⟩

end GMP.Search.Mini

