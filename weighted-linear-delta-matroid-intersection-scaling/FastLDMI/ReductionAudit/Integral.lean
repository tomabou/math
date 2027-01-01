import FastLDMI.ReductionAudit.Semantics
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-! # Magnitude estimates in the denominator-one representation -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

namespace Fits

variable {M : ℕ} {p q : ℚ}

theorem zero : Fits L 0 := ⟨0,by simp, Nat.zero_le _⟩

theorem one (h : 1 ≤ L) : Fits L 1 := ⟨1,by simp,h⟩

theorem of_int {b : ℤ} (h : b.natAbs ≤ L) : Fits L (b : ℚ) :=
  ⟨_,rfl,h⟩

theorem of_nat {b : ℕ} (h : b ≤ L) : Fits L (b : ℚ) :=
  ⟨(b : ℤ),by simp, by simpa using h⟩

theorem grow (h : Fits L p) (k : L ≤ M) : Fits M p := by
  obtain ⟨b,u,v⟩ := h
  exact ⟨b,u,v.trans k⟩

theorem neg (h : Fits L p) : Fits L (-p) := by
  obtain ⟨b,rfl,v⟩ := h
  exact ⟨-b,(Int.cast_neg _).symm,by rwa [Int.natAbs_neg]⟩

theorem add (h : Fits L p) (k : Fits M q) : Fits (L+M) (p+q) := by
  obtain ⟨a,rfl,w⟩ := h
  obtain ⟨b,rfl,z⟩ := k
  exact ⟨a+b,(Int.cast_add _ _).symm,(Int.natAbs_add_le _ _).trans (Nat.add_le_add w z)⟩

theorem add_le {B : ℕ} (h : Fits L p) (k : Fits M q) (e : L + M ≤ B) : Fits B (p+q) :=
  (h.add k).grow e

end Fits

end FastLDMI.ReductionAudit
