import GMP.Tour.Ranks

/-!
# Contraction of straight pieces

The old order is partitioned by strict starts including a final sentinel.
If the next pointer is unchanged inside every piece and sends each last
element to another piece's first element, it induces a circuit on pieces.
-/

namespace GMP.Tour

structure Pieces (L k : ℕ) (b : ℕ → ℕ) : Prop where
  nonempty : 0 < k
  first : b 0 = 0
  last : b k = L
  lt : ∀ i j, i < j → j ≤ k → b i < b j

structure Compression (L k : ℕ) (b next step : ℕ → ℕ) : Prop extends Pieces L k b where
  bound : ∀ i < k, step i < k
  straight : ∀ i < k, ∀ x, b i ≤ x → x+1 < b (i+1) → next x = x+1
  endLink : ∀ i < k, next (b (i+1)-1) = b (step i)

variable {L k i j x : ℕ} {b next step f g : ℕ → ℕ}

namespace Pieces

theorem le (p : Pieces L k b) (h : i ≤ j) (hj : j ≤ k) : b i ≤ b j := by
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (p.lt _ _ lt hj).le

theorem inc (p : Pieces L k b) (hi : i < k) : b i < b (i+1) :=
  p.lt _ _ (Nat.lt_succ_self _) hi

theorem start (p : Pieces L k b) (hi : i < k) : b i < L := p.last ▸ p.lt _ _ hi le_rfl

theorem stop (p : Pieces L k b) (hi : i < k) : b (i+1) ≤ L := p.last ▸ p.le hi le_rfl

theorem enclosed (p : Pieces L k b) (hx : x < L) :
    ∃ i < k, b i ≤ x ∧ x < b (i+1) := by
  induction x with
  | zero =>
    exact ⟨0,p.nonempty,p.first.le,p.first.symm.trans_lt (p.inc p.nonempty)⟩
  | succ x ih =>
    obtain ⟨i,hi,lo,up⟩ := ih (by omega)
    by_cases hold : x+1 < b (i+1)
    · exact ⟨i,hi,by omega,hold⟩
    have eq : x+1 = b (i+1) := by omega
    have more : i+1 < k := by
      by_contra bad
      rw [show i+1 = k by omega,p.last] at eq
      omega
    exact ⟨i+1,more,eq.ge,eq.trans_lt (p.inc more)⟩

theorem unique (p : Pieces L k b) (hi : i < k) (hj : j < k)
    (lo : b i ≤ b j) (up : b j < b (i+1)) : i = j := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (up.not_ge (p.le lt hj.le)).elim
  · rfl
  exact (lo.not_gt (p.lt _ _ gt hi.le)).elim

end Pieces

namespace Compression

theorem circuit (p : Compression L k b next step) (h : Cycle L next) :
    Cycle k step := by
  refine ⟨p.nonempty,p.bound,?_⟩
  rintro P ⟨i,hi,yes⟩ closed
  let Q := fun x => ∃ j < k, P j ∧ b j ≤ x ∧ x < b (j+1)
  have stay : ∀ x < L, Q x → Q (next x) := by
    rintro x _ ⟨j,hj,ok,lo,up⟩
    by_cases more : x+1 < b (j+1)
    · rw [p.straight j hj x lo more]
      exact ⟨j,hj,ok,by omega,more⟩
    have eq : next x = b (step j) := by
      have link := p.endLink _ hj
      rwa [show b (j+1)-1 = x by omega] at link
    rw [eq]
    exact ⟨_,p.bound j hj,closed _ hj ok,le_rfl,p.inc (p.bound j hj)⟩
  have all := h.all Q ⟨b i,p.start hi,i,hi,yes,le_rfl,p.inc hi⟩ stay
  intro j hj
  obtain ⟨t,ht,ok,lo,up⟩ := all _ (p.start hj)
  exact p.unique ht hj lo up ▸ ok

theorem on_piece (p : Compression L k b next step) (c : Cycle L next)
    (r : Ranks L next 0 f g) (hi : i < k) (lo : b i ≤ x) (up : x < b (i+1)) :
    f x = f (b i) + (x-b i) := by
  induction x, lo using Nat.le_induction with
  | base => simp
  | succ x lo ih =>
    have same := p.straight i hi x lo up
    have adv := r.advance c (show x < L by have := p.stop hi; omega)
      (by rw [same]; omega)
    rw [same,ih (by omega)] at adv
    omega

theorem shift (p : Compression L k b next step) (c : Cycle L next)
    (r : Ranks L next 0 f g) (hi : i < k) (ne : step i ≠ 0) :
    f (b (step i)) = f (b i) + (b (i+1)-b i) := by
  have gt := p.inc hi
  have endLt := p.stop hi
  have link := p.endLink _ hi
  have pos := p.lt 0 (step i) (by omega) (p.bound _ hi).le
  rw [p.first] at pos
  have adv := r.advance c (show b (i+1)-1 < L by omega) (by omega)
  rw [link,p.on_piece (x := b (i+1)-1) c r hi (by omega) (by omega)] at adv
  omega

theorem smooth (p : Compression L k b next step) (c : Cycle L next)
    (r : Ranks L next 0 f g) : Smooth L f (fun x => ∃ i < k, b i = x) := by
  intro x hx miss
  obtain ⟨i,hi,lo,up⟩ := p.enclosed (show x < L by omega)
  have more : x+1 < b (i+1) := by
    by_contra stop
    have eq : b (i+1) = x+1 := by omega
    by_cases last : i+1 = k
    · rw [last,p.last] at eq
      omega
    exact miss ⟨i+1,by omega,eq⟩
  have same := p.straight _ hi _ lo more
  have adv := r.advance c (show x < L by omega) (by rw [same]; omega)
  rwa [same] at adv

end Compression
end GMP.Tour
