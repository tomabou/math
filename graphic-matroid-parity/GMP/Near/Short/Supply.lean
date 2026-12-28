import GMP.Near.Short.Lines

/-!
# Cost and refinement of the computed cut arrays
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Near.Bins

variable {z : Depot} {m n : Matrix} {K H : ℕ} {a : Array Cut} {c d : Cuts}

def Assigned (z : Depot) (m : Matrix) (K i : ℕ) (v : Cut) :=
  v = line z m (i/K) (i%K) ∧ v.1 < 4

theorem supply (ok : Stock z) (w : Written a (owners (file z)*K) (Assigned z m K)) :
    Supplied z m K (K,a) := by
  have atEntry (u) (hu : u < owners (file z)) (j) (hj : j < K) :
      cut (K,a) u j = line z m u j ∧ (cut (K,a) u j).1 < 4 := by
    obtain ⟨v,hv,p⟩ := w.cell _ (join_lt hu hj)
    have pos := (Nat.zero_le _).trans_lt hj
    unfold join at hv
    simp only [Assigned,join,Nat.mul_comm u,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj] at p
    simpa only [cut,Cuts.size,hv,Option.getD_some] using p
  have atBlank (u) (hu : owners (file z) ≤ u) (j) (_ : j < K) :
      cut (K,a) u j = (0,0) := by
    have lt := w.size.le.trans ((Nat.mul_le_mul_right K hu).trans (Nat.le_add_right _ j))
    simp only [cut,Cuts.size,Array.getElem?_eq_none lt,Option.getD_none]
  refine ⟨rfl,fun u hu j hj => (atEntry u hu j hj).1,atBlank,ok,?_⟩
  intro u j hj
  rcases Nat.lt_or_ge u (owners (file z)) with hu|hu
  · exact (atEntry u hu j hj).2
  change (cut (K,a) u j).1 < 4
  rw [atBlank _ hu _ hj]
  decide

theorem lines_spec {E : Type} (p : Picker E) :
    ∃ D, ∀ S m z K C e, Stock z → Observes p S m (file z) K C → S.valid e →
      let y := lines p ((z,K),e)
      Supplied z m K y.1 ∧ y.2 ≤ D+owners (file z)*K*(D+C) := by
  obtain ⟨A,write⟩ := produce_spec (0,0) (amountFormula E) (readSlot p)
  obtain ⟨B,read⟩ := readSlot_spec p
  refine ⟨A+B+7,?_⟩
  intro S m z K C e ok observes valid
  have price (i) (hi : i < owners (file z)*K) :
      let y := readSlot p (((z,K),e),i)
      Assigned z m K i y.1 ∧ y.2 ≤ B+C := by
    obtain ⟨eq,lt,time⟩ := read _ _ _ _ _ _ ok observes valid i hi
    exact ⟨⟨eq,lt⟩,time⟩
  obtain ⟨w,time⟩ := write ((z,K),e) _ _ price
  refine ⟨supply ok w,time.trans (Nat.add_le_add (by omega) ?_)⟩
  exact Nat.mul_le_mul_left (owners (file z)*K) (by omega)

def Progress (s : File) (m n : Matrix) (K H : ℕ) :=
  K ≤ H ∧ ∀ i < entries s, ∀ j < K, ∃ k < H, n (Bins.row s i) k = m (Bins.row s i) j

theorem Supplied.later (old : Supplied z m K c) (new : Supplied z n H d)
    (next : Progress (file z) m n K H) : Refines c d := by
  intro u j hj
  have lt := hj.trans_eq old.width
  have le := lt.trans_le next.1
  rcases Nat.lt_or_ge u (owners (file z)) with hu|hu
  · rw [old.entry u hu j lt]
    by_cases pos : 0 < number z.1.2 u
    · obtain ⟨k,hk,eq⟩ := next.2 _ (sample_spec old.correct.1 hu pos).1 j lt
      refine ⟨k,hk.trans_eq new.width.symm,?_⟩
      rw [new.entry u hu k hk,line,line,ite_eq_left pos,ite_eq_left pos]
      exact eq
    refine ⟨j,le.trans_eq new.width.symm,?_⟩
    rw [new.entry u hu j le,line,line,ite_eq_right pos,ite_eq_right pos]
  exact ⟨j,le.trans_eq new.width.symm,(new.blank u hu j le).trans (old.blank u hu j lt).symm⟩

end GMP.Near.Short
