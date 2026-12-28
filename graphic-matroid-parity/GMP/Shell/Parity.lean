import GMP.Shell.Sweep

/-!
# Correctness of backwards propagation

The invariant is the symmetric difference of the projections of all
flagged *unprocessed* references. During a backward step the current
gate is removed from this sum and replaced by its three parents.
-/

namespace GMP.Shell.Tape

open GMP.Cost GMP.Reduction.ArrayCode
open scoped symmDiff

variable {m : ℕ} {V : ℕ → Finset (Fin m)} {a : Flags} {r i : ℕ}

def pending (V : ℕ → Finset (Fin m)) (a : Flags) : ℕ → Finset (Fin m)
  | 0 => ∅
  | r+1 => if flag a r then pending V a r ∆ V r else pending V a r

@[simp] theorem flip_size (a : Flags) (i : ℕ) : (flip i a).1.size = a.size :=
  Array.size_setIfInBounds

@[simp] theorem flip_cost (a : Flags) (i : ℕ) : (flip i a).2 = 5 := rfl

theorem flip_read (hi : i < a.size) (j : ℕ) :
    flag (flip i a).1 j = if i = j then !(flag a j) else flag a j := by
  by_cases eq : i = j
  · subst j
    simp [flip,Cost.bind,Cost.read,Cost.neg,Cost.write,flag,hi]
  simp [flip,Cost.bind,Cost.read,Cost.neg,Cost.write,flag,hi,eq]

theorem pending_congr {b : Flags} (h : ∀ j < r, flag a j = flag b j) :
    pending V a r = pending V b r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pending,pending,h _ (by omega),ih (fun _ hj => h _ (by omega))]

theorem pending_flip (hr : r ≤ a.size) (hi : i < r) :
    pending V (flip i a).1 r = pending V a r ∆ V i := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [pending,pending,flip_read (by omega)]
    by_cases eq : i = r
    · subst i
      have prior : pending V (flip r a).1 r = pending V a r :=
        pending_congr (fun j hj => by rw [flip_read (by omega),ite_eq_right (by omega)])
      cases b : flag a r <;> simp [prior,symmDiff_symmDiff_cancel_right]
    · rw [ite_eq_right eq,ih (by omega) (by omega)]
      cases b : flag a r <;> simp [symmDiff_right_comm]

theorem pending_init (V : ℕ → Finset (Fin m)) (len r : ℕ) :
    pending V (Array.replicate len false) r = ∅ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : flag (Array.replicate len false) r = false := by
      simp only [flag,Array.getElem?_replicate]
      split <;> rfl
    simp [pending,ih,e]

@[simp] theorem two_size (p : Seed) (a : Flags) : (two p a).1.size = a.size := by
  simp [two,Cost.bind]

@[simp] theorem two_cost (p : Seed) (a : Flags) : (two p a).2 = 11 := rfl

@[simp] theorem three_size (p : Gate) (a : Flags) : (three p a).1.size = a.size := by
  simp [three,Cost.bind]

@[simp] theorem three_cost (p : Gate) (a : Flags) : (three p a).2 = 17 := rfl

theorem pending_two {p : Seed} (hr : r ≤ a.size) (hl : p.1 < r) (hu : p.2 < r) :
    pending V (two p a).1 r = (pending V a r ∆ V p.1) ∆ V p.2 := by
  simp only [two,Cost.bind]
  rw [pending_flip (by simpa) hu,pending_flip hr hl]

theorem pending_three {p : Gate} (hr : r ≤ a.size) (hp : earlier r p) :
    pending V (three p a).1 r = pending V a r ∆ combine V p := by
  simp only [three,Cost.bind]
  rw [pending_two (by simpa) hp.2.1 hp.2.2,pending_flip hr hp.1]
  simp only [combine,symmDiff_assoc]

variable {g : Array Gate} {s : Array Seed}

theorem feed_spec (ok : Ready m g s) :
    let len := m+1+g.size
    let z := loop s.size (feed s) (Array.replicate len false)
    z.1.size = len ∧ pending V z.1 len = effects V s s.size ∧
    z.2 ≤ 1+s.size*15 := by
  let len := m+1+g.size
  let P := fun i (a : Flags) => a.size = len ∧ pending V a len = effects V s i
  have init : P 0 (Array.replicate len false) := ⟨Array.size_replicate,pending_init _ _ _⟩
  have step (i) (hi : i < s.size) (a) (ha : P i a) :
      P (i+1) (feed s i a).1 ∧ (feed s i a).2 ≤ 13 := by
    change P (i+1) (two (seed s i) a).1 ∧ (1+(two (seed s i) a).2+1) ≤ 13
    refine ⟨⟨(two_size ..).trans ha.1,?_⟩,by simp⟩
    rw [pending_two ha.1.ge (ok i hi).1 (ok i hi).2,ha.2,effects]
  obtain ⟨h,c⟩ := loop_bound P init step
  exact ⟨h.1,h.2,c⟩

end GMP.Shell.Tape

namespace GMP.Shell.Tape

open GMP.Cost GMP.Reduction.ArrayCode
open scoped symmDiff

variable {m : ℕ} {V : ℕ → Finset (Fin m)} {g : Array Gate} {a : Flags}

theorem back_step (ok : Valid g V) {i j : ℕ} (eq : j+1+i = g.size)
    (sz : a.size = m+1+g.size) :
    let z := back g (m+1) g.size i a
    z.1.size = a.size ∧ pending V z.1 (m+1+j) = pending V a (m+1+j+1) ∧
    z.2 ≤ 27 := by
  have lt : j < g.size := by omega
  have hsub : g.size - (i+1) = j := by omega
  have hbound : m+1+j ≤ a.size := by omega
  have changeSum := pending_three (V := V) hbound (ok.acyclic j lt)
  rw [← ok.value j lt] at changeSum
  simp only [back,Cost.bind,Cost.add,Cost.sub,hsub,branch,Cost.read]
  cases hit : flag a (m+1+j) with
  | false =>
    unfold flag at hit
    simp [hit,pending,flag,ret]
  | true =>
    change a[m+1+j]?.getD false = true at hit
    simp only [hit,ite_true,three_size,three_cost,pending,flag]
    exact ⟨trivial,changeSum,by decide⟩

theorem back_spec (ok : Valid g V) (sz : a.size = m+1+g.size) :
    let z := loop g.size (back g (m+1) g.size) a
    z.1.size = a.size ∧ pending V z.1 (m+1) = pending V a a.size ∧
    z.2 ≤ 1+g.size*29 := by
  let P := fun i (b : Flags) => b.size = a.size ∧
    pending V b (m+1+(g.size-i)) = pending V a a.size
  have init : P 0 a := ⟨rfl,by rw [Nat.sub_zero,← sz]⟩
  have step (i) (hi : i < g.size) (b) (hb : P i b) :
      P (i+1) (back g (m+1) g.size i b).1 ∧ (back g (m+1) g.size i b).2 ≤ 27 := by
    obtain ⟨hs,hp,hc⟩ := back_step ok (i := i) (j := g.size-(i+1))
      (by omega) (hb.1.trans sz)
    rw [show m+1+(g.size-(i+1))+1 = m+1+(g.size-i) by omega] at hp
    exact ⟨⟨hs.trans hb.1,hp.trans hb.2⟩,hc⟩
  obtain ⟨h,c⟩ := loop_bound P init step
  exact ⟨h.1,by simpa using h.2,c⟩

theorem leaf_spec (ok : Valid g V) (a : Flags) (p : Fin m) {r : ℕ} (hr : r ≤ m+1) :
    p ∈ pending V a r ↔ p.val+1 < r ∧ flag a (p.val+1) = true := by
  induction r with
  | zero => simp [pending]
  | succ r ih =>
    have atLeaf : p ∈ V r ↔ p.val+1 = r := by
      cases r with
      | zero => simp [ok.empty]
      | succ r =>
        let q : Fin m := ⟨r,by omega⟩
        have eq : V (r+1) = {q} := ok.label q
        simp [eq,Fin.ext_iff,q]
    rw [pending]
    by_cases eq : p.val+1 = r
    · subst r
      cases h : flag a (p.val+1) <;>
        simp [h,Finset.mem_symmDiff,ih (by omega),atLeaf]
    · cases h : flag a r <;>
        simp [Finset.mem_symmDiff,ih (by omega),atLeaf,eq,
          show p.val+1 < r+1 ↔ p.val+1 < r by omega]

end GMP.Shell.Tape
