import FastLDMI.Tier.Tiny.Sweep

/-! # Disjoint union of certified components -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


structure Sections (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K)
    (g : V → V) (y : Store V K) (M : Polar.Change V K) : Prop where
  coordinates : Grouped g M
  internal : Aligned g y.B
  cache : ∀ h, Cache Q Y (partOf g h) y M
  normal : ∀ h, Normal m Y (partOf g h) y
  clear : ∀ h, Clear Y (partOf g h) y δ

theorem member (g : V → V) (i : V) : partOf g (g i) i := belongs.mpr rfl

namespace Sections
variable (s : Sections m δ Q Y g y M)
include s

theorem center (i : V) : g (y.m i) = g i :=
  belongs.mp ((s.cache _).internal (member _ i))

theorem refines : Merges y.m g := by
  intro i j d; rw [← s.center i,← s.center j,d]

theorem trim (h : V) : PartOf y.m All (partOf g h) :=
  ⟨fun _ _ => trivial,fun _ _ _ _ d => (partOf_closed _ _ (s.refines d)).mp⟩

theorem stored (i : V) :
    Stored Q Y (region All y.m (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
  rw [← (s.trim _).region_eq (member g i)]
  exact (s.cache _).stored i (member g i)

theorem joined : Cache Q Y All y M := by
  refine ⟨⟨fun i _ => (s.cache _).fixed i (member g i),fun i _ => (s.stored i).face,
    ?_,?_,?_,fun i _ => (s.cache _).diag i (member g i),?_⟩,fun i _ => s.stored i⟩
  · intro i j _ _ n
    exact (s.cache _).block i j (member g (slot i)) (belongs.mpr (s.coordinates n).symm) n
  · intro i j _ _ n
    exact (s.cache _).price i j (member g i) (belongs.mpr (s.internal n).symm) n
  · intro i j _ _
    by_cases u : g i = g j
    · exact (s.cache _).skew i j (member g i) (belongs.mpr u.symm)
    have a : y.B i j = 0 := by_contra fun n => u (s.internal n)
    have b : y.B j i = 0 := by_contra fun n => u (s.internal n).symm
    rw [a,b,neg_zero]
  intro i j _ _ n
  exact (s.cache _).border i j (member g i) (belongs.mpr (s.internal n).symm) n

theorem all_normal : Normal m Y All y := by
  intro i _
  rw [← (s.trim _).region_eq (member g i)]
  exact s.normal _ _ (member g i)

theorem all_clear : Clear Y All y δ := by
  intro i _
  rw [← (s.trim _).region_eq (member g i)]
  exact s.clear _ _ (member g i)

end Sections

end
end FastLDMI.Tier.Tiny
