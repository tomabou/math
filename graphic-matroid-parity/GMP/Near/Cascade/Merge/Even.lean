import GMP.Near.Cascade.Merge.Sequence

/-!
# Transfer across a sampling edge

The merged list contains child entries at one-based even ranks.
Once t of these have been passed, the only undecided entry is
child index 2t. Duplicates at the query key are included.
-/

namespace GMP.Near.Cascade.Merge

def even (f : ℕ → ℕ) (n i : ℕ) :=
  if i < n/2 then f (2*i+1) else 0

def correction (f : ℕ → ℕ) (n q t : ℕ) :=
  if decide (2*t < n) && decide (f (2*t) ≤ q) then 2*t+1 else 2*t

variable {f : ℕ → ℕ} {n q t i j : ℕ}

theorem even_mono (h : MonotoneKeys f n) : MonotoneKeys (even f n) (n/2) := by
  intro i j le hj
  rw [even,even,ite_eq_left (le.trans_lt hj),ite_eq_left hj]
  exact h (by omega) (by omega)

theorem even_cut (h : MonotoneKeys f n) (a : Prefix (even f n) (n/2) q t) :
    Prefix f n q (correction f n q t) := by
  have len := a.length
  have short : ∀ i < 2*t, f i ≤ q := by
    intro i hi
    have index : t-1 < n/2 := by omega
    have lt : t-1 < t := by omega
    have chosen := (a.iff _ index).mp lt
    rw [even,ite_eq_left index] at chosen
    exact (h (show i ≤ 2*(t-1)+1 by omega) (by omega)).trans chosen
  have long : ∀ i < n, 2*t < i → q < f i := by
    intro i hi li
    have index : t < n/2 := by omega
    have skipped := mt (a.iff _ index).mpr (Nat.lt_irrefl _)
    rw [even,ite_eq_left index] at skipped
    exact (lt_of_not_ge skipped).trans_le (h (by omega) hi)
  simp only [correction,Bool.and_eq_true,decide_eq_true_eq]
  split
  next yes =>
    refine ⟨by omega,?_⟩
    intro i hi
    exact ⟨fun lt => (h (Nat.le_of_lt_succ lt) yes.1).trans yes.2,
      fun hit => lt_of_not_ge fun ge => (long i hi ge).not_ge hit⟩
  next no =>
    refine ⟨by omega,?_⟩
    intro i hi
    refine ⟨short i,?_⟩
    intro hit
    exact lt_of_not_ge fun le => no ⟨le.trans_lt hi,(h le hi).trans hit⟩

end GMP.Near.Cascade.Merge
