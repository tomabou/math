import GMP.Tour.Swaps
import GMP.Tour.Inverse

/-!
# Computing the order of compressed pieces

Each sorted cut remembers its original index. At the end of a piece
we proceed to the piece whose original index is the mate of the next
cut. An inverse permutation supplies that index in constant time.
-/

namespace GMP.Tour.Swaps

open GMP.Cost GMP.Reduction.ArrayCode

def base (a : Points) (L : ℕ) (ids : Array ℕ) (i : ℕ) :=
  if i < count a then cut a (load ids i) else L

def jump (a : Points) (ids rev : Array ℕ) (i : ℕ) :=
  if i+1 < count a then load rev (mate (load ids (i+1))) else 0

variable {L i j : ℕ} {a : Points} {next : ℕ → ℕ} {ids rev : Array ℕ}

theorem ordered (h : Swaps L next a) (o : Order.Indexing (key a) (count a) ids) :
    Pieces L (count a) (base a L ids) := by
  have pos : 0 < count a := Nat.zero_lt_succ _
  refine ⟨pos,?_,by simp [base],?_⟩
  · obtain ⟨j,hj,zero⟩ := o.onto pos
    have lo := o.le (Nat.zero_le _) hj
    rw [(key_eq ..).1,(key_eq ..).1,zero,cut] at lo
    rw [base,ite_eq_left pos]
    omega
  intro i j lt hj
  have hi := lt.trans_le hj
  rw [base,ite_eq_left hi,base]
  split
  · next up =>
    have le := o.le lt.le up
    rw [(key_eq ..).1,(key_eq ..).1] at le
    exact le.lt_of_ne (fun eq => lt.ne (o.inj hi up (h.inj (o.bound hi) (o.bound up) eq)))
  exact h.bound (o.bound hi)

theorem seen (o : Order.Indexing (key a) (count a) ids) {x : ℕ} (hx : altered a x) (L : ℕ) :
    ∃ i < count a, base a L ids i = x+1 := by
  obtain ⟨j,hj,rfl⟩ := hx
  obtain ⟨i,hi,eq⟩ := o.onto (show j+1 < count a from Nat.succ_lt_succ hj)
  exact ⟨i,hi,by rw [base,ite_eq_left hi,eq,cut]⟩

theorem straight (h : Swaps L next a) (o : Order.Indexing (key a) (count a) ids)
    (hi : i < count a) (x : ℕ) (lo : base a L ids i ≤ x) (up : x+1 < base a L ids (i+1)) :
    next x = x+1 := by
  have p := h.ordered o
  apply h.fixed _ (up.trans_le (p.stop hi))
  intro hit
  obtain ⟨j,hj,eq⟩ := seen o hit L
  have same := p.unique hi hj (by omega) (by omega)
  subst j
  omega

theorem compression (h : Swaps L next a) (o : Order.Indexing (key a) (count a) ids)
    (v : Order.Inverse (count a) ids rev) :
    Compression L (count a) (base a L ids) next (jump a ids rev) := by
  have p := h.ordered o
  refine ⟨p,?_,fun _ hi => h.straight o hi,?_⟩
  · intro i _
    unfold jump
    split
    · next ok => exact v.bound _ (mate_bound (o.bound ok))
    exact p.nonempty
  intro i hi
  unfold jump
  split
  · next ok =>
    have bound := o.bound ok
    have nz : load ids (i+1) ≠ 0 := by
      intro eq
      have gt := p.lt 0 (i+1) (Nat.zero_lt_succ _) ok.le
      rw [p.first,base,ite_eq_left ok,eq,cut] at gt
      exact (lt_irrefl 0) gt
    have mateLt := mate_bound bound
    rw [base,ite_eq_left ok,h.mate_link bound nz,base,ite_eq_left (v.bound _ mateLt),
      v.right _ mateLt]
  · next last =>
    rw [show i+1 = count a by omega,p.last,p.first,h.marker]

theorem cut_iff (o : Order.Indexing (key a) (count a) ids) {x L : ℕ} :
    (∃ i < count a, base a L ids i = x) ↔ x = 0 ∨ ∃ y, altered a y ∧ x = y+1 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [base,ite_eq_left hi]
    have bound := o.bound hi
    cases eq : load ids i with
    | zero => exact .inl rfl
    | succ j =>
      rw [eq] at bound
      exact .inr ⟨leg a j,⟨j,Nat.succ_lt_succ_iff.mp bound,rfl⟩,rfl⟩
  rintro (rfl | ⟨y,hy,rfl⟩)
  · obtain ⟨i,hi,eq⟩ := o.onto (show 0 < count a from Nat.zero_lt_succ _)
    exact ⟨i,hi,by rw [base,ite_eq_left hi,eq,cut]⟩
  exact seen o hy L

end GMP.Tour.Swaps
