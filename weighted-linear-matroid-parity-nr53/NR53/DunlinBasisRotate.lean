import NR53.WideLabUpperFace
import NR53.PivotTransfer
import NR53.DunlinBasisRow

/-! Pair legs and singletons have disjoint supports. A second real exchange toggles the first domain by symmetric difference. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Module Skew Wedge Wedge.Spin Wedge.Spin.Deferred
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n m : ℕ}
  {S T T' : Selection r} {J K V Y : Selection p} {a : Layout p S n}
  {A : Mat F r p} {H : Form F (Fin n → F)}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {X Z : List (Fin n)} {i : Fin n}
  {τ : Reprice.Task (Ordinary.Name p S) m} {e : Fin m ↪ Fin n}

namespace Layout

theorem leg_domain (a : Layout p S n) (V : Selection p) (T : Selection r)
    (k : Fin p × Bool) : a.leg k ∈ a.domain V T ↔ k.1 ∈ V := by
  change _ ∈ a.order V ++ a.cuts T ↔ _
  rw [List.mem_append,a.real,a.single]
  constructor
  · rintro (⟨i,h,b,r⟩|⟨i,_,r⟩)
    · rw [a.pair r];exact h
    · exact (a.apart k i r.symm).elim
  · exact fun h => .inl ⟨_,h,k.2,rfl⟩

theorem only_unit (a : Layout p S n) (V : Selection p) (T : Selection r)
    (h : i ∉ Set.range a.leg) : i ∈ a.domain V T ↔ i ∈ a.cuts T := by
  change _ ∈ a.order V ++ a.cuts T ↔ _
  rw [List.mem_append,or_iff_right]
  intro u
  obtain ⟨j,_,b,r⟩ := a.real.mp u
  exact h ⟨_,r.symm⟩

theorem xor_domain (a : Layout p S n) (V Y : Selection p) (e : T ⊆ S) (k : T' ⊆ T) (i : Fin n) :
    i ∈ a.domain (V ∆ Y) T' ↔
      (i ∈ a.domain V T ∧ i ∉ (a.restrict e).domain Y T' ∨
       i ∈ (a.restrict e).domain Y T' ∧ i ∉ a.domain V T) := by
  by_cases h : i ∈ Set.range a.leg
  · obtain ⟨j,rfl⟩ := h
    have t := (a.restrict e).leg_domain Y T' j
    change a.leg j ∈ _ ↔ _ at t
    rw [a.leg_domain,a.leg_domain,t,mem_symmDiff]
  rw [a.only_unit _ _ h,a.only_unit _ _ h,(a.restrict e).only_unit _ _ h]
  obtain ⟨d,r⟩ := a.split_off e k
  rw [← r,List.mem_append]
  exact ⟨fun u => u.elim (fun x => .inr ⟨x,d x⟩)
    (fun x => .inl ⟨x,fun y => d y x⟩),by tauto⟩

end Layout

/-! Update all candidates, including those not used by the current search, through a reversal of a real support. -/
theorem Represents.rotate (b : Represents A J S a u)
    (sub : T ⊆ S) (nodup : Z.Nodup) (support : {i | i ∈ Z} = a.domain V T)
    (eq : ∀ z, u ((toggle F Z).symm z) ≠ 0 ↔ v z ≠ 0) :
    Represents A (J ∆ V) T (a.restrict sub) v := by
  intro Y T' e X h m
  obtain ⟨l,n,d,c⟩ := Upper.parity (F:=F) (List.nodup_reverse.mpr nodup) h
  have same : {i | i ∈ l} = a.domain (V ∆ Y) T' := by
    ext i
    have r : i ∈ Z ↔ i ∈ a.domain V T := Set.ext_iff.mp support i
    have t : i ∈ X ↔ i ∈ (a.restrict sub).domain Y T' := Set.ext_iff.mp m i
    rw [Set.mem_ofPred_eq,d,List.mem_reverse,r,t,a.xor_domain V Y sub e]
  obtain ⟨v₀,w,g⟩ := c
  rw [← eq,Spin.inverse,← from_empty h,← Spin.append,g,from_empty n,map_smul,
    smul_eq_mul,symmDiff_assoc,← b _ _ (e.trans sub) l n same]
  simp [w]

theorem Represents.vacuum (b : Represents A J S a u) :
    u 1 ≠ 0 ↔ Completed A J S := by
  have empty : {i | i ∈ ([] : List (Fin n))} = a.domain ∅ S := by
    ext i
    change i ∈ ([] : List (Fin n)) ↔ i ∈ a.order ∅ ++ a.cuts S
    simp [a.real,a.single]
  have t := b ∅ S (Finset.Subset.refl _) [] List.nodup_nil empty
  rw [show J ∆ ∅ = J from symmDiff_bot J] at t
  exact t

end NR53.Branched
