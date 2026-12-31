import NR53.UseMinor
import NR53.UseGated
import NR53.SlimGauge
import NR53.GroupFixed
import NR53.TakeUnits

/-! Name the physical leaves by the input pair numbers. A dummy gate is never selectable in the root family and needs no fictitious ID. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}
open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}
variable {m : Fin n → Fin n} {i : Fin n}
variable {b : ℕ} {Y : Finset (Name p S)}
open Wedge.Recover
variable {y : Drive F} {V : Selection p}

section
open scoped Classical

def namedLeaves (R : Hubs D H) (y : Drive F) (k : H) : Tagged F (Fin n) (Fin p) :=
  if e : ∃ i : Fin p, R.tag (.inl i) = k then
    Wedge.Recover.ordinary F (evalAt n y.1.2) (Front.paint n y) (R.hub k) {i | R.ofAxis i = k} e.choose
  else fun J w b a c => J = ∅ ∧ seedParts R y k w b a c

def realId (p : ℕ) (S : Selection r) (i : Fin p) : Name p S := .inl i

namespace Physical
variable (h : Physical A e R place g)
include h

theorem labeled (y : Drive F) :
    Initial R (others R g) (evalAt n y.1.2) (Front.paint n y) (realId p S) (namedLeaves R y) := by
  intro k l
  have m : ∃ i : Fin p, R.tag (.inl i) = k := by
    obtain ⟨i|i,t⟩ := R.exists_tip k
    · exact ⟨i,t⟩
    · have e : R.tag (.inr i) = k := t
      exact ((h.name_off _).mp (by rwa [e]) i rfl).elim
  refine ⟨m.choose,m.choose_spec,?_,?_⟩
  · intro i t u
    obtain ⟨j,rfl⟩ := (R.cover i).resolve_left (by rwa [t])
    exact congrArg R.tip (h.old_tags (t.trans m.choose_spec.symm))
  · rw [namedLeaves,dite_eq_left m]

end Physical

end

/-! The initial ID blocks are the inverse images of the original tags. Decoding a real change mask toggles exactly the real pairs in that mask. -/
section

namespace Physical
variable (h : Physical A e R place g)
include h

end Physical

open scoped symmDiff

theorem by_change (J V : Selection p) (S : Selection r) :
    Describes J (J ∆ V) S S (V.image (realId p S)) := by
  refine ⟨Subset.refl _,fun i => ?_,fun i => ?_⟩
  · simp [realId]
    tauto
  · simp [realId]

end

/-! A paid set of actual leaf IDs toggles the current basis to a tight basis on the exact remaining singleton set, respecting all restrictions in the query. -/
section
open scoped symmDiff
variable [DecidableEq F] [Fintype H]
namespace SignedChart
variable (a : SignedChart A e w (shift L M) R place g x) (v : Feasible A w L J S)

end SignedChart
end

end NR53.Ordinary
