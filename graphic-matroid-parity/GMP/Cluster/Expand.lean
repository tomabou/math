import GMP.Cluster.Emit

/-!
# Linear-time construction of the attachment schedule

A write either creates the head of a new pending interval in a vacant
cell or skips an empty interval. Previous assignments are preserved
throughout the scan.
-/

namespace GMP.Cluster.Comb

open GMP.Cost GMP.Reduction.ArrayCode

variable {n i : ℕ} {a : Array ℕ} {t : Book}

theorem initial (h : Series n a) : Progress n a 0 (start n).1 := by
  let t := set (Array.replicate n (0,0)) (0,2,n)
  have view (j : ℕ) : ticket t j = if 0 < n ∧ 0 = j then (2,n) else (0,0) := by
    unfold t
    rw [set_eq _ _ (by simp)]
    simp only [ticket,Array.getElem?_replicate]
    split_ifs <;> rfl
  rw [(start_spec n).1]
  refine ⟨by rw [set_size,Array.size_replicate],?_,by simp,?_⟩
  · intro pos
    exact (view 0).trans (ite_eq_left ⟨pos,rfl⟩)
  change Queue n a t 0
  constructor
  · intro pos
    simp [stop,view,pos]
  intro j _ lt active
  have pos := (Nat.zero_le _).trans_lt lt
  have eq : j = 0 := by
    by_contra bad
    simp [stop,view,Ne.symm bad] at active
  subst j
  rw [show stop t 0 = n by simp [stop,view,pos]]
  refine ⟨⟨pos,le_rfl,fun x _ hx => h.high x hx⟩,?_,by simp⟩
  intro k hk _
  simp [stop,view,hk.ne]

theorem Progress.at_emit (p : Progress n a i t) (h : Series n a)
    (hi : i < n) (j : ℕ) :
    ticket (emit a i t) j =
    if load a i < stop t i ∧ load a i = j then (branchId i,stop t i) else
    if i+1 < load a i ∧ i+1 = j then (oldId i,load a i) else ticket t j := by
  have bound := (p.tail hi).1.limit
  rw [emit,set_eq _ _ (by rw [set_size,p.size]; exact bound),
    set_eq _ _ (by rw [p.size]; exact h.high i hi)]
  rfl

theorem Progress.step (p : Progress n a i t) (h : Series n a) (hi : i < n) :
    Progress n a (i+1) (emit a i t) := by
  obtain ⟨blk,zero⟩ := p.tail hi
  have low := h.low i hi
  have high := blk.closed i le_rfl blk.positive
  have stable (j : ℕ) (active : 0 < stop t j) : ticket (emit a i t) j = ticket t j := by
    rw [p.at_emit h hi]
    split
    · next eq => exact (active.ne' (zero j (by omega) (by omega))).elim
    split
    · next eq => exact (active.ne' (zero j (by omega) (by omega))).elim
    rfl
  have old : stop (emit a i t) i = stop t i :=
    congrArg Prod.snd (stable i (p.queue.front hi))
  have sibling (lt : load a i < stop t i) :
      ticket (emit a i t) (load a i) = (branchId i,stop t i) := by
    rw [p.at_emit h hi,ite_eq_left ⟨lt,rfl⟩]
  have child (lt : i+1 < load a i) :
      ticket (emit a i t) (i+1) = (oldId i,load a i) := by
    rw [p.at_emit h hi,ite_eq_right (by omega),ite_eq_left ⟨lt,rfl⟩]
  refine ⟨by rw [emit,set_size,set_size,p.size],?_,?_,?_⟩
  · intro pos
    have active : 0 < stop t 0 := by rw [stop,p.first pos]; exact pos
    exact (stable _ active).trans (p.first pos)
  · intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
    · exact ⟨high.trans_eq old.symm,old.trans_le blk.limit,child,
        fun less => (sibling (less.trans_eq old)).trans (congrArg (branchId _ , ·) old.symm)⟩
    exact (p.done j lt).transfer h (lt.trans hi) stable
  have tail : Queue n a (emit a i t) (stop t i) := by
    apply (p.queue.trim hi).transfer
    intro j hj
    rw [p.at_emit h hi,ite_eq_right (by omega),ite_eq_right (by omega)]
  have rest : Queue n a (emit a i t) (load a i) := by
    rcases high.eq_or_lt with eq|lt
    · rw [eq]; exact tail
    apply tail.prepend
    · exact ⟨lt,blk.limit,fun x hx => blk.closed x (low.le.trans hx)⟩
    · rw [stop,sibling lt]
    intro j hj top
    rw [stop,p.at_emit h hi,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact zero j (low.trans hj) top
  rcases (Nat.succ_le_of_lt low).eq_or_lt with eq|lt
  · rw [show i+1 = load a i from eq]; exact rest
  apply rest.prepend
  · exact ⟨lt,h.high i hi,fun x hx => h.nested i hi _ (by omega)⟩
  · exact congrArg Prod.snd (child lt)
  intro j hj top
  rw [stop,p.at_emit h hi,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact zero j (by omega) (top.trans_le high)

theorem expand_spec (h : Series n a) :
    let z := expand (n,a)
    Progress n a n z.1 ∧ z.2 ≤ 7+25*n := by
  have step (i : ℕ) (hi : i < n) (t : Book) (p : Progress n a i t) :
      Progress n a (i+1) (next a i t).1 ∧ (next a i t).2 ≤ 20 := by
    obtain ⟨eq,cost⟩ := next_spec a i t
    exact ⟨eq.symm ▸ p.step h hi,cost⟩
  obtain ⟨ok,c⟩ := loop_bound (Progress n a) (initial h) step
  have price := (start_spec n).2
  exact ⟨ok,by simp only [expand,Cost.bind]; omega⟩

end GMP.Cluster.Comb
