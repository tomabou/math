import GMP.Small.Fuse

/-!
# A prefix certificate for the one-pass forest construction

The selected edges connect every class they span. The unused input cells
are unchanged and the output slots are still empty. For every possible
future right-hand side the offsets are the differences of one pinned
potential. No right-hand side is evaluated by the construction itself.
-/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy Finset

abbrev Buffers := Cells × Array Bool × Tape

variable {n e : ℕ} {g : Graph n e}

structure Witness (g : Graph n e) (c : Color n) (S : Finset (Fin e)) (d : Cells)
    (t : Tape) (k : ℕ) (z : Fin e → Bit) (p : Fin n → Bit) : Prop where
  pinned : Pinned c p
  edge : Correct g S z p
  offsets : Links d e p (forward t (inject 0 z))
  spare : ∀ i : Fin e, k ≤ i.val → forward t (inject 0 z) i.val = z i
  clear : ∀ v : Fin n, forward t (inject 0 z) (e+n+v.val) = 0

structure Ready (g : Graph n e) (k : ℕ) (q : Buffers) (c : Color n)
    (S : Finset (Fin e)) : Prop where
  valid : Valid c q.1
  mask_size : q.2.1.size = k
  mask : ∀ i : Fin e, i.val < k → q.2.1[i.val]? = some (decide (i ∈ S))
  inside : ∀ i ∈ S, i.val < k
  closed : ∀ i : Fin e, i.val < k → c (g i).1 = c (g i).2
  connects : Connects g S c
  fit : Fits (capacity n e) q.2.2
  len : q.2.2.size ≤ k*(2*Time.width n+1)
  all : ∀ z, ∃ p, Witness g c S q.1 q.2.2 k z p

variable {c : Color n} {S : Finset (Fin e)} {d : Cells} {s t : Tape}
  {q : Buffers} {i : Fin e} {a b : Fin n} {p : Fin n → Bit} {z : Fin e → Bit}

theorem Ready.skip (r : Ready g i.val q c S) (bad : c (g i).1 = c (g i).2) :
    Ready g (i.val+1) (q.1,q.2.1.push false,q.2.2) c S := by
  refine ⟨r.valid,by simp [r.mask_size],?_,fun j hj => by have := r.inside j hj; omega,
    ?_,r.connects,r.fit,?_,?_⟩
  · intro j hj
    have eq : q.2.1.size = i.val := r.mask_size
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with u|u
    · rw [Array.getElem?_push,eq,ite_eq_right u.ne,r.mask _ u]
    have old : j ∉ S := fun h => (r.inside _ h).ne u
    rw [Array.getElem?_push,eq,ite_eq_left u]
    simp [old]
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with u|u
    · exact r.closed _ u
    exact (Fin.ext u).symm ▸ bad
  · exact r.len.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro x
  obtain ⟨y,h⟩ := r.all x
  exact ⟨y,h.pinned,h.edge,h.offsets,fun j hj => h.spare j (by omega),h.clear⟩

theorem Witness.fuse (h : Witness g c S d s i.val z p)
    (valid : Valid c d) (prev : ∀ j ∈ S, c (g j).1 = c (g j).2)
    (dir : Direction a b (c (g i).1) (c (g i).2))
    (ne : a ≠ b) (proc : Process g c d i a s t) :
    Witness g (merge c a b) (insert i S) (Greedy.attach d a.val b.val).1 t (i.val+1) z
      (shifted c a (delta p (z i) (g i)) p) := by
  have ha : c a = a ∧ c b = b := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨valid.fixed _,valid.fixed _⟩
  obtain ⟨m,k⟩ := proc p _ h.pinned h.offsets
  rw [h.spare i le_rfl] at m
  refine ⟨h.pinned.shifted_eq valid ha.2 ne _,h.edge.shifted_eq prev ne dir,
    h.offsets.attach valid h.pinned ha.1 ha.2 ne _ m,?_,?_⟩
  · intro j hj
    rw [k _ (by omega) (.inl j.isLt),h.spare _ (by omega)]
  intro v
  rw [k _ (by omega) (.inr (by omega)),h.clear]

theorem Ready.link (r : Ready g i.val q c S) (diff : c (g i).1 ≠ c (g i).2)
    (fit : Fits (capacity n e) t) (len : t.size ≤ q.2.2.size+2*Time.width n+1)
    (proc : Process g c q.1 i (arrow q.1 c (g i)).1 q.2.2 t) :
    Ready g (i.val+1) (linked q.1 c (g i),q.2.1.push true,t) (joined q.1 c (g i))
      (insert i S) := by
  have dir := direction q.1 c (g i)
  refine ⟨r.valid.linked _ diff,by simp [r.mask_size],?_,?_,?_,r.connects.merge dir,fit,?_,?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with u|u
    · have ne : j ≠ i := fun eq => u.ne (congrArg Fin.val eq)
      rw [Array.getElem?_push,r.mask_size,ite_eq_right u.ne,r.mask _ u]
      simp [ne]
    have eq : j = i := Fin.ext u
    rw [Array.getElem?_push,r.mask_size,ite_eq_left u]
    simp [eq]
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact Nat.lt_succ_self _
    exact (r.inside j h).trans (Nat.lt_succ_self _)
  · intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with u|u
    · exact congrArg (redirect _ _) (r.closed j u)
    rw [show j = i from Fin.ext u]
    exact dir.merged
  · dsimp only
    rw [Nat.succ_mul]
    have := r.len
    omega
  intro x
  obtain ⟨y,h⟩ := r.all x
  exact ⟨_,h.fuse r.valid (fun j hj => r.closed j (r.inside j hj)) dir
    (dir.distinct.mpr diff) proc⟩

end GMP.Small
