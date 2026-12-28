import GMP.Near.Virtual.Pointer

/-!
# The linked virtual forest and all offline lookup results
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample GMP.Near.Radix

structure Linked (s : Store) (a : Tape) (R N K H : ℕ) (z : Journal) : Prop where
  reg : Registry s R N K H a
  link : ∀ {u}, Live a u → Pointer s a z u

structure Transcript (s : Store) (a q : Tape) (R N K H : ℕ) (b : Array ℕ)
    (z : Journal) : Prop where
  sweep : Sweep s a q R N K H b
  linked : Linked s a R N K H z
  size : z.size = events a q
  trace : ∀ e < events a q, Peak s a (Open a b (position b e+1)) (current z e)

variable {s : Store} {a q : Tape} {b : Array ℕ} {R N K H u v i j e : ℕ}
  {z : Journal} {p : State}

theorem Track.advance_top (st : Track s a q b (position b e) p)
    (h : Sweep s a q R N K H b) (he : e < events a q) :
    Peak s a (Open a b (position b e+1)) (advance a p e).1 := by
  by_cases zero : idAt a (e/2) = 0
  · have prev := st.top.congr (fun u => (h.idle he zero u).symm)
    simpa only [advance,next,ite_eq_left zero] using prev
  have live : Live a (e/2) := zero
  generalize eq : e/2 = u at live
  have cases : e = enter u ∨ e = leave u := by unfold enter leave; omega
  rcases cases with rfl|rfl
  · simp only [advance,next_enter live]
    exact (Peak.here live s).congr (fun _ => (h.entered live _).symm)
  simp only [advance,next_leave live]
  exact (st.link u live (h.increasing live)).predecessor.congr
    (fun _ => (h.left live _).symm)

theorem Track.process (st : Track s a q b (position b e) p)
    (h : Sweep s a q R N K H b) (he : e < events a q) :
    Track s a q b (position b e+1) (advance a p e) := by
  have peak := st.advance_top h he
  refine ⟨Array.size_setIfInBounds.trans st.size,peak,?_,?_⟩
  · intro i hi lt
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|old
    · obtain rfl := h.locate hi he eq
      rw [current]
      simp only [advance,record_here (hi.trans_eq st.size.symm)]
      exact peak
    have ne := mt (congrArg (position b)) old.ne.symm
    simp only [advance,current,record_old ne]
    exact st.trace i hi old
  intro u hu lt
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|old
  · obtain rfl := h.locate (enter_lt hu q) he eq
    exact st.push h hu
  exact (st.link u hu old).preserve h hu old _

theorem Track.done (st : Track s a q b (events a q) p)
    (h : Sweep s a q R N K H b) : Transcript s a q R N K H b p.2 :=
  ⟨h,⟨h.reg,fun hu => st.link _ hu (h.sorted.pos_lt (enter_lt hu q))⟩,st.size,
    fun e he => st.trace e he (h.sorted.pos_lt he)⟩

theorem scan_spec (h : Sweep s a q R N K H b) :
    let y := scan (a,b)
    Transcript s a q R N K H b y.1.2 ∧ y.2 ≤ 5+27*events a q := by
  have size := h.sorted.size
  let P := Track s a q b
  have base : P 0 (0,Array.replicate b.size (0,0,0)) :=
    ⟨Array.size_replicate.trans size,⟨.inl rfl,fun _ hu => (Nat.not_lt_zero _ hu.2.1).elim⟩,
      fun _ _ lt => (Nat.not_lt_zero _ lt).elim,fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  have work (i) (hi : i < b.size) (w) (st : P i w) :
      P (i+1) (step i (a,b) w).1 ∧ (step i (a,b) w).2 ≤ 22 := by
    obtain ⟨eq,c⟩ := step_spec a b w i
    rw [eq]
    have live := hi.trans_eq size
    have pre : Track s a q b (position b (load b i)) w := by
      rw [h.sorted.pos_get live]
      exact st
    have post := pre.process h (h.sorted.valid _ live)
    rw [h.sorted.pos_get live] at post
    exact ⟨post,c⟩
  obtain ⟨st,c⟩ := loop_bound P base work
  have done : Track s a q b (events a q)
      (loop b.size (fun i => step i (a,b)) (0,Array.replicate b.size (0,0,0))).1 := by
    exact Eq.mp (congrArg (fun n => Track s a q b n _) size) st
  refine ⟨done.done h,?_⟩
  simp only [scan,Cost.bind,Cost.size,alloc]
  omega

theorem Transcript.lookup (h : Transcript s a q R N K H b z) (hj : j < q.size) :
    Anchor s a (item q j).1 (item q j).2 (current z (probe a j)) :=
  h.sweep.probed hj (h.trace _ (probe_lt a hj))

end GMP.Near.Virtual
