import GMP.Near.Cascade.Merge.Advance

/-!
# A full merge answers three predecessor queries

The record at zero is a logical sentinel. Record j+1 contains the
key at zero-based index j and all three counts after that key.
-/

namespace GMP.Near.Cascade.Merge

abbrev Rows := ℕ → Node

def keys (w : Rows) (i : ℕ) := (w (i+1)).1

structure Sequence (s : Streams) (n : Sizes) (w : Rows) (m : ℕ) : Prop where
  init : w 0 = zero
  step : ∀ i < m, Transition s n (w i) (w (i+1))

def Counts (s : Streams) (n : Sizes) (q : ℕ) (v : Sizes) :=
  Prefix s.1 n.1 q v.1 ∧ Prefix s.2.1 n.2.1 q v.2.1 ∧ Prefix s.2.2 n.2.2 q v.2.2

variable {s : Streams} {n : Sizes} {w z : Rows} {m i j p q : ℕ}

theorem Sequence.valid (a : Sequence s n w m) (hi : i ≤ m) : Valid s n (w i) := by
  cases i
  · rw [a.init]
    exact Valid.zero ..
  exact (a.step _ hi).valid

theorem Sequence.count (a : Sequence s n w m) (hi : i ≤ m) : total (w i).2 = i := by
  induction i with
  | zero => rw [a.init]; rfl
  | succ i ih => rw [(a.step i hi).step,ih (Nat.le_of_succ_le hi)]

theorem Sequence.mono (a : Sequence s n w m) : MonotoneKeys (keys w) m := by
  intro i j lt hj
  induction j,lt using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (Nat.lt_of_succ_lt hj)).trans (a.step _ hj).next

theorem Sequence.grow (a : Sequence s n w m) (eq : ∀ i ≤ m, z i = w i)
    (endp : Transition s n (w m) (z (m+1))) : Sequence s n z (m+1) := by
  refine ⟨(eq 0 (Nat.zero_le _)).trans a.init,?_⟩
  intro i lt
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|less
  · rwa [eq _ le_rfl]
  rw [eq _ less.le,eq _ less]
  exact a.step i less

theorem Sequence.transfer (a : Sequence s n w (total n))
    (cut : Prefix (keys w) (total n) q p) :
    Counts s n q (w p).2 := by
  have fit := (a.valid cut.length).fits
  have lower : Lower s (w p).2 q := by
    cases p with
    | zero => rw [a.init]; simp [Lower,zero,Below]
    | succ p =>
      have le : (w (p+1)).1 ≤ q := (cut.iff p cut.length).mp (Nat.lt_succ_self _)
      have yes := (a.valid cut.length).lower
      exact ⟨yes.1.extend le,yes.2.1.extend le,yes.2.2.extend le⟩
  have upper : Upper s n (w p).2 (q+1) := by
    rcases cut.length.eq_or_lt with rfl|small
    · rw [fit.eq (a.count le_rfl).symm.le]
      exact ⟨fun _ lt ge => (lt.not_ge ge).elim,fun _ lt ge => (lt.not_ge ge).elim,
        fun _ lt ge => (lt.not_ge ge).elim⟩
    have above : q < (w (p+1)).1 :=
      lt_of_not_ge (mt (cut.iff p small).mpr (Nat.lt_irrefl _))
    have yes := (a.step p small).bound
    exact ⟨fun _ lt le => above.trans_le (yes.1 _ lt le),
      fun _ lt le => above.trans_le (yes.2.1 _ lt le),
      fun _ lt le => above.trans_le (yes.2.2 _ lt le)⟩
  have make (f : ℕ → ℕ) (d c) (le : c ≤ d) (lo : Below f c q) (hi : Above f d c (q+1)) :
      Prefix f d q c :=
    ⟨le,fun i lt => ⟨lo i,fun yes => lt_of_not_ge fun ge => (Nat.not_succ_le_self _)
      ((hi i lt ge).trans yes)⟩⟩
  exact ⟨make _ _ _ fit.1 lower.1 upper.1,make _ _ _ fit.2.1 lower.2.1 upper.2.1,
    make _ _ _ fit.2.2 lower.2.2 upper.2.2⟩

end GMP.Near.Cascade.Merge
