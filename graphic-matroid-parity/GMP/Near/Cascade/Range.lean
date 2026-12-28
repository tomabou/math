import GMP.Near.Cascade.Owner

/-!
# A physical bound independent of the number of rows
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Near.Radix GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route
open GMP.Reduction.ArrayCode

def physicalKey (x : Frame) (e : ℕ) := 2*x.id (e/2)+e%2

variable {x : Frame} {R K r u v i j e f : ℕ} {d : Atlas}

theorem Ordered.short (h : Ordered x R K d) (hr : r < R) :
    length d r ≤ 2*K+2 := by
  let A := Finset.range (length d r)
  let g := fun i => physicalKey x (event d r i)
  have fits (i) (hi : i ∈ A) : g i < 2*K+2 := by
    have yes := h.active hr (Finset.mem_range.mp hi)
    have lt : x.id (event d r i/2) ≤ K := (h.link.reg.valid yes.1).2.2
    unfold g physicalKey
    omega
  have inj : Set.InjOn g A := by
    intro i hi j hj eq
    have li := Finset.mem_range.mp hi
    have lj := Finset.mem_range.mp hj
    obtain ⟨ui,ri,_⟩ := h.active hr li
    obtain ⟨uj,rj,_⟩ := h.active hr lj
    simp only [g,physicalKey,Frame.id] at eq
    have same := h.link.reg.unique ui uj (ri.trans rj.symm)
      (show idAt x.a (event d r i/2) = idAt x.a (event d r j/2) by omega)
    have key : event d r i = event d r j := by omega
    apply Nat.add_left_cancel (n := start d r)
    rw [← h.at_event hr li,← h.at_event hr lj,key]
  have card := Finset.card_le_card_of_injOn g
    (show Set.MapsTo g A (Finset.range (2*K+2)) from
      fun a m => Finset.mem_range.mpr (fits a m)) inj
  simpa [A] using card

theorem Ordered.total (h : Ordered x R K d) :
    ∑ r ∈ Finset.range R, length d r ≤ 2*x.a.size := by
  have partialSum (i) (hi : i ≤ R) :
      ∑ r ∈ Finset.range i, length d r ≤
        if i = 0 then 0 else stop d (i-1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have pre := ih (Nat.le_of_succ_le hi)
      have low : (if i = 0 then 0 else stop d (i-1)) ≤ start d i := by
        split
        · exact Nat.zero_le _
        next pos => exact h.disjoint (by omega) hi
      rw [Finset.sum_range_succ,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,length]
      have := (h.range hi).1
      omega
  apply (partialSum R le_rfl).trans
  split
  · exact Nat.zero_le _
  next pos => exact (h.range (show R-1 < R by omega)).2

end GMP.Near.Cascade
