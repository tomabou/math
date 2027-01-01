import FastLDMI.Material.Ink

/-!
# Ordered fans with intervening scalar increments

The background table ignores fan operations. One scan of all
increments snapshots its currently queried rows.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

structure Tape (K : Type) (n k : ℕ) where
  scheme : Scheme K k n
  hub : Fin k → Fin n
  start : List (Ink K n)
  after : Fin k → List (Ink K n)

namespace Tape

variable (T : Tape K n k)

def ink : (t : ℕ) → t ≤ k → ℕ
  | 0, _ => T.start.length
  | t+1, h => ink t (by omega) + (T.after ⟨t,h⟩).length

def total := T.ink k le_rfl

def ground (A : Sq K n) : (t : ℕ) → t ≤ k → Sq K n
  | 0, _ => fill A T.start
  | t+1, h => fill (ground A t (by omega)) (T.after ⟨t,h⟩)

def source (A : Sq K n) : Rect K k n :=
  of fun i => T.ground A i.val i.isLt.le (T.hub i)

def replace (Y : Rect K k n) (i : Fin k) (r : Fin n → K) : Rect K k n :=
  of (Function.update Y i r)

def prefixRows (A : Sq K n) (t : ℕ) : Rect K k n :=
  of fun i => if i.val < t then T.source A i else 0

theorem prefix_zero (A : Sq K n) : T.prefixRows A 0 = 0 := by
  ext i j; simp [prefixRows]

theorem prefix_all (A : Sq K n) : T.prefixRows A k = T.source A := by
  ext i j; simp [prefixRows]

theorem prefix_succ (A : Sq K n) (i : Fin k) :
    T.prefixRows A (i.val+1) =
      replace (T.prefixRows A i.val) i (T.ground A i.val i.isLt.le (T.hub i)) := by
  ext j x
  by_cases e : j=i
  · subst j; simp [prefixRows,source,replace]
  · have z : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [prefixRows,replace,of_apply,Function.update_of_ne e,z]

omit [Field K] in
theorem ink_eq : T.total = T.start.length + ∑ i, (T.after i).length := by
  suffices ∀ t (h : t ≤ k),
      T.ink t h = T.start.length + ∑ i : Fin k, if i.val < t then (T.after i).length else 0 by
    simpa [total] using this k le_rfl
  intro t h
  induction t with
  | zero => simp [ink]
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    have e (j : Fin k) : (if j.val < t+1 then (T.after j).length else 0) =
        (if j.val < t then (T.after j).length else 0) +
        (if j=i then (T.after i).length else 0) := by
      by_cases q : j=i
      · subst j; simp [i]
      have o : j.val ≠ t := fun v => q (Fin.ext v)
      simp only [if_neg q,add_zero,show j.val < t+1 ↔ j.val < t by omega]
    simp only [ink,ih,e,sum_add_distrib]
    simp [i,add_assoc]

end Tape
end
end FastLDMI.Material
