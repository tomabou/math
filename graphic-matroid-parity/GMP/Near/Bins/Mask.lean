import GMP.Near.Bins.Paint

/-!
# Persistence of the table of individual entries
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

def clear (z : Depot) :=
  Cost.bind (Cost.size z.1.1.2) fun n =>
  Cost.bind (Cost.add n 1) fun m => alloc m false

theorem checkedClear : Checked Bit (fun z => keep z (clear z)) := by
  unfold clear
  apply letKeep (.size (.snd (.fst (.fst .arg))))
  apply letKeep (.idx .add (.snd .arg) (.lit .index 1))
  exact .output (.extend .bit (.snd .arg) (.lit .bit false)) (.split (.comp .fst .fst) .arg)

def Partial (x : Epoch) (a : Mask) :=
  a.size = length x.1+1 ∧ ∀ i < length x.1, flag a i = true → Marked x i

def ExactMask (x : Epoch) (a : Mask) :=
  a.size = length x.1+1 ∧ ∀ i < length x.1, flag a i = true ↔ Marked x i

theorem clear_spec (x : Epoch) :
    Partial x (clear x.1).1 ∧ (clear x.1).2 ≤ 8+3*length x.1 := by
  simp only [clear,Cost.bind,Cost.size,Cost.add,alloc]
  refine ⟨⟨Array.size_replicate,?_⟩,by unfold length file entries; omega⟩
  intro i hi
  have lt : i < x.1.1.1.2.size+1 := Nat.lt_succ_of_lt hi
  simp [flag,lt]

variable {x : Epoch} {z : Depot} {c d : Cuts} {q : Queue} {a : Mask} {i t n : ℕ}

theorem ExactMask.later (h : ExactMask (z,c) a) (step : Refines c d) : Partial (z,d) a :=
  ⟨h.1,fun _ hj yes => ((h.2 _ hj).mp yes).later step⟩

theorem Correct.within (h : Correct x) (lt : t < base x n) :
    ∃ u < n, Within x u t := by
  induction n with
  | zero => rw [h.base_zero] at lt; omega
  | succ n ih =>
    rcases lt_or_ge t (base x n) with earlier | here
    · obtain ⟨u,hu,m⟩ := ih earlier
      exact ⟨u,Nat.lt_succ_of_lt hu,m⟩
    exact ⟨n,Nat.lt_succ_self _,here,lt⟩

theorem Queued.marks (h : Queued x q) (ok : Correct x) (hi : i < length x.1) :
    (∃ j < q.size, (locate q j).2 = i) ↔ Marked x i := by
  constructor
  · rintro ⟨j,lt,eq⟩
    obtain ⟨u,hu,m⟩ := ok.within (n := heads x) (lt.trans_eq h.size)
    rcases h.sound u hu j m with ⟨k,_,hit⟩ | empty | ⟨l,marked,_,hit⟩
    · rw [hit] at eq; exact (hi.ne eq.symm).elim
    · rw [empty] at eq; exact (hi.ne eq.symm).elim
    rw [hit] at eq
    exact (show l = i from eq) ▸ marked
  intro m
  obtain ⟨j,whereAt,hit⟩ := h.solo i m
  exact ⟨j,(whereAt.lt ok (ok.1.good.fit i hi)).trans_eq h.size.symm,
    by rw [hit]; rfl⟩

theorem refreshed (ok : Correct x) (h : Queued x q) (partialMask : Partial x a) :
    ExactMask x (update (q,a)).1 ∧ (update (q,a)).2 ≤ 3+5*slots x := by
  obtain ⟨⟨sz,get⟩,pay⟩ := update_spec q a
  refine ⟨⟨sz.trans partialMask.1,?_⟩,by rw [h.size] at pay; exact pay⟩
  intro i hi
  rw [get i ((Nat.lt_succ_of_lt hi).trans_eq partialMask.1.symm),h.marks ok hi]
  exact or_iff_right_of_imp (partialMask.2 i hi)

end GMP.Near.Bins
