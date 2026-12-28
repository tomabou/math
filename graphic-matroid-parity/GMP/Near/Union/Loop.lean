import GMP.Near.Union.Price

/-!
# Account for the whole search

The pending-closure bound in the fuel uses vertex count. In the
time bound the rank is charged only for successful answers.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost

variable {E : Type}

def Enough (W : World E) (p : Work) (s : Machine E) (fuel : ℕ) :=
  3*credit s.1.1.2+p.length+3*(count W.g+1) ≤ fuel+3*active p

def extra (W : World E) (r : ℕ) := if r = 0 then 0 else 3*(W.h+1)

def Priced (W : World E) (c : Call) (A : ℕ) (p : Work) (s : Machine E) (z : Run (Machine E)) :=
  Finished W c z.1 ∧
  z.2 + W.bank z.1.1.1.1 + A*(3*credit z.1.1.1.2 + 3*active p) ≤
    W.bank s.1.1.1 + A*(3*credit s.1.1.2 + p.length + extra W z.1.2.2)

variable {W : World E} {c : Call} {p q : Work} {n A : ℕ}
    {s : Machine E} {b : Backend E} {H C : ℕ} {y : Run (Output E)} {z : Run (Machine E)}

theorem Enough.next (h : Enough W p s (n+1))
    (dec : Decreases p q s.1.1.2 y.1.1.1.1.2) : Enough W q y.1.1 n := by
  unfold Enough at h ⊢
  unfold Decreases at dec
  omega

theorem Progress.stop (before : Running W c p s) (ne : p ≠ [])
    (h : Progress W c p s y.1) (flag : y.1.2 = true) :
    Finished W c y.1.1 ∧
    3*credit y.1.1.1.1.2+3*active p+1 ≤
      3*credit s.1.1.2+p.length+extra W y.1.1.2.2 := by
  rcases h with ⟨_,nz,done,less⟩|⟨q,run,last,dec⟩
  · refine ⟨done,?_⟩
    rw [extra,ite_eq_right nz]
    have := before.frontier.deferred.height
    have := List.length_pos_iff.mpr ne
    omega
  have := last.mp flag
  subst q
  refine ⟨run.end_of_stack,?_⟩
  simp only [Decreases,active_nil,List.length_nil] at dec
  omega

theorem Paid.stop (before : Running W c p s) (ne : p ≠ [])
    (h : Paid W c A p s y) (flag : y.1.2 = true) :
    Priced W c A p s (y.1.1,y.2+2) := by
  obtain ⟨ok,less⟩ := Progress.stop (y := y) before ne h.1 flag
  have pay := Nat.mul_le_mul_left A less
  rw [Nat.mul_add _ _ 1,Nat.mul_one] at pay
  have := h.2
  exact ⟨ok,by simp only; omega⟩

theorem Paid.next (h : Paid W c A p s y) (dec : Decreases p q s.1.1.2 y.1.1.1.1.2)
    (last : Priced W c A q y.1.1 z) :
    Priced W c A p s (z.1,y.2+3+z.2) := by
  have pay := Nat.mul_le_mul_left A dec
  have := h.2
  obtain ⟨ok,cost⟩ := last
  refine ⟨ok,?_⟩
  simp only [Nat.mul_add,Nat.mul_one] at pay cost ⊢
  omega

theorem loop_spec (bound : HeaderBound b H) (laws : Laws b W C) (hc : W.Legal c)
    (h : Running W c p s) (ne : p ≠ []) (fuel : Enough W p s n) (ix : ℕ) :
    Priced W c (H+C+23) p s
      (untilFrom (fun _ => step b W.g c) n ix s) := by
  induction n generalizing p s ix with
  | zero =>
    have := h.frontier.deferred.count
    have := List.length_pos_iff.mpr ne
    unfold Enough at fuel
    omega
  | succ n ih =>
    have pay := price bound laws hc h ne
    rw [untilFrom]
    split
    next stop => exact pay.stop h ne stop
    next go =>
      rcases pay.1 with ⟨stop,_⟩ | ⟨q,ok,last,dec⟩
      · exact absurd stop go
      exact pay.next dec (ih ok (mt last.mpr go)
        (fuel.next (y := step b W.g c s) dec) (ix+1))

end GMP.Near.Union
