import Rank2.Eliminate.GroundValue

/-!
A finite cutoff for exceptional characteristics.

Every divisibility test comes either from an inverse or from an atomic
equality. Collect the maximum magnitude of the integers tested along
the characteristic-zero computation. Above this cutoff every answer,
including the choice of inverse branches, is unchanged.
-/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.Ground

def limit : Tm → ℕ
  | .var _ | .zero | .one => 0
  | .neg t => limit t
  | .add s t | .mul s t => max (limit s) (limit t)
  | .inv t => max (limit t) (value 0 t).1.natAbs

def bound : Fml → ℕ
  | .yes | .no => 0
  | .eq s t => max (max (limit s) (limit t)) (difference 0 s t).natAbs
  | .and p q | .or p q => max (bound p) (bound q)
  | .not p => bound p

variable {n : ℕ}

theorem test_large {a : ℤ} (ha : a.natAbs < n) :
    (n : ℤ) ∣ a ↔ ((0 : ℕ) : ℤ) ∣ a := by
  rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs (a:=((0:ℕ):ℤ))]
  simp only [Int.natAbs_natCast,zero_dvd_iff]
  exact ⟨fun h => by
    by_contra he
    exact Nat.not_le.mpr ha (Nat.le_of_dvd (Nat.pos_of_ne_zero he) h),
    fun h => h.symm ▸ dvd_zero n⟩

theorem value_large (s : Tm) (hs : limit s < n) : value n s = value 0 s := by
  induction s with
  | var | zero | one => rfl
  | neg t ht => simp only [value,ht hs]
  | add s t hs' ht | mul s t hs' ht =>
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
    simp only [value,hs' h₁,ht h₂]
  | inv t ht =>
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
    simp only [value,ht h₁,reciprocal,test_large h₂]

theorem eval_large (p : Fml) (hp : bound p < n) : p.eval (same n) = p.eval (same 0) := by
  induction p with
  | yes | no => rfl
  | eq s t =>
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
    obtain ⟨hs,ht⟩ := max_lt_iff.mp h₁
    have hu : difference n s t = difference 0 s t := by
      simp only [difference,value_large s hs,value_large t ht]
    simp only [Fml.eval,same,hu,test_large h₂]
  | and p q hi hj | or p q hi hj =>
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
    simp only [Fml.eval,hi h₁,hj h₂]
  | not p hi => simp only [Fml.eval,hi hp]

end Rank2.Synth.Eliminate.Ground
