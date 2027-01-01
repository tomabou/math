import FastLDMI.Global.Finder.Wave

/-! # The debt of an entire marked run is controlled by its true side support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Pressure
open Shadow Inventory
variable {V A : Type} [Fintype V] {i : V} {L C M n : ℕ}

variable {e : A → Test V} {xs ys zs : List A} {x : A} {g : A → ℕ}
    {a b c : Wave V}

def plan (e : A → Test V) (buckets : Finset ℕ) : Schedule A :=
  ⟨peak e,valid e,11,buckets⟩

namespace Follows

theorem local_peak (h : Follows e g a xs b) (L : ℕ) :
    L * (peak e L xs - 11) ≤ 12 * weighted g xs := by
  have q (i : V) (p : continuous e xs i) :
      L * depth e L xs i ≤ L * 11 + 12 * weighted g xs := by
    rw [depth,if_pos p]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans
      ((h.total p L).trans (Nat.add_le_add_right (Nat.mul_le_mul_left L (b.bounded L i)) _))
  by_cases m : (univ : Finset V).Nonempty
  · obtain ⟨i,_,w⟩ := Finset.exists_mem_eq_sup univ m (depth e L xs)
    rw [peak,w]
    by_cases p : continuous e xs i
    · rw [Nat.mul_sub]
      exact Nat.sub_le_iff_le_add'.mpr (q i p)
    simp [depth,p]
  rw [not_nonempty_iff_eq_empty] at m
  simp [peak,m]

theorem crosses (h : Follows e g a xs b) (L : ℕ) :
    Crosses (peak e L) 11 L 12 g xs := by
  intro ys t
  obtain ⟨_,_,s⟩ := h.restrict t
  exact s.local_peak L

theorem fund (h : Follows e g a xs b) (S : Finset ℕ) (M n : ℕ) :
    (plan e S).debt M n xs ≤ S.card * (M^3 * (12*weighted g xs)) :=
  (plan e S).fund (fun L _ => h.crosses L)

end Follows

end Pressure

end
end FastLDMI.Global.Finder
