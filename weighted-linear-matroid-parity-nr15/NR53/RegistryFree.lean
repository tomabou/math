import NR53.RegistryWalk
import NR53.RegistrySeed
import NR53.UseChart
import NR53.MaskedMinimum
import NR53.HistoryModel

/-! The original pair identifiers establish the induction invariant. The gates need no record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
open Packing
namespace Physical
variable (h : Physical A e R place g)

section

include h

theorem initial_two (k : H) : ¬R.Broad k := by
  intro t
  obtain ⟨i,j,s,u,v,q,w⟩ := t.two
  obtain ⟨a,rfl⟩ := (R.cover i).resolve_left (by rwa [s])
  obtain ⟨b,rfl⟩ := (R.cover j).resolve_left (by rwa [u])
  exact w (congrArg R.tip (h.old_tags (s.trans u.symm)))

theorem initial_tags (o : OnRoot R y)
    (f : ∀ i : Fin p, d i.val = (R.tip (.inl i)).val) (i : Fin p) :
    y.1.1.2.1 (d i.val) = (R.hub (R.tag (.inl i))).val := by
  rw [f,o.data.hub];rfl

end

/-! The two directory bounds follow solely from the initial layout and the placement of unit tips on distinct rows. -/
section

include h

theorem complete_layout : Function.Bijective place := by
  refine ⟨h.inj,fun i => ?_⟩
  rcases R.cover i with e|⟨j,rfl⟩
  · obtain ⟨j,t⟩ := R.exists_tip (R.ofAxis i)
    refine ⟨(j,true),?_⟩
    rw [← h.hub_slot,show R.tag j = R.ofAxis i from t]
    exact e.symm
  exact ⟨(j,false),(h.tip_slot _).symm⟩

theorem initial_sizes (sl : realRows R x) :
    p ≤ n ∧ n ≤ 4*(massOf (small n x.1.1.2)+p+1) := by
  have e : (p+S.card)*2 = n := by
    simpa [End,Name] using Fintype.card_congr (Equiv.ofBijective place h.complete_layout)
  let b : S → ↥(small n x.1.1.2) := fun i => ⟨R.tip (.inr i),by simp [small,sl i]⟩
  have a : Function.Injective b := by
    intro i j l
    have u : R.tip (.inr i) = R.tip (.inr j) := congrArg Subtype.val l
    exact Sum.inr.inj (h.old_tags (congrArg R.ofAxis u))
  have v : S.card ≤ (small n x.1.1.2).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective b a
  unfold massOf; omega

end

end Physical
end

/-! The terminal equality and the physical directory of a signed chart arise from the same labelled run, for any admissibility mask. -/
section
open scoped symmDiff
variable [DecidableEq F] [Fintype H]
open Packing
namespace SignedChart
variable (a : SignedChart A e w (shift L M) R place g x) (v : Feasible A w L J S)

end SignedChart
end

end NR53.Ordinary
