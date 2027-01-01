import FastLDMI.Coast.Sail

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


open Star
/-- A large star together with the reached ordinary sites on which
its hub has zero contact. -/
structure Tail (h q : V → V) (B : Matrix V V K) (p : V)
    (H R : Finset V) : Prop where
  fiber : ∀ i, i ∈ H ↔ h i = p
  pivot : p ∈ H
  sep : Disjoint H R
  calm : Calm h B (H ∪ R)
  other : Mirror h q R
  quiet : ∀ i ∈ H ∪ R, B p i = 0
  span : ∀ r, r p = 0 → ¬sees h B (H ∪ R) (unitVec K p) r →
    ∀ i ∈ H ∪ R, r i = 0

theorem Center.tail (z : Center h B A p X L t) (e : ∀ i, i ∈ H ↔ h i = p)
    (k : p ∈ H) (w : Mirror h q (A.zone \ H)) :
    Tail h q B p H (X.zone \ H) := by
  have r : H ⊆ X.zone := fun i n => z.bright.whole _ z.mem _
    (((e _).mp n).trans ((e _).mp k).symm)
  have j := union_sdiff_of_subset r
  refine ⟨e,k,disjoint_sdiff_self_right,by rw [j];exact z.calm,
    w.sub (sdiff_subset_sdiff z.sub Subset.rfl),by rw [j];exact z.quiet,?_⟩
  rw [j]
  intro g v l i n
  have m : X.off g := by
    by_contra y
    exact l ((z.bright.power g y).change fun _ o => ⟨z.normal _ o,rfl⟩)
  rw [m _ n,z.key,v,zero_mul]

namespace Tail
variable (w : Tail h q B p H s)
include w

theorem fixed : h p = p := (w.fiber _).mp w.pivot

theorem whole : Whole h H := by
  intro i n j b
  exact (w.fiber _).mpr (b.trans ((w.fiber _).mp n))

theorem calm_side : Calm h B s := dark_tail w.calm w.whole w.sep

theorem clean : Clean q B s := w.other.clean w.calm_side

theorem pair (n : i ∈ H) : ({p,i} : Finset V) ⊆ H := insert_subset w.pivot
  (singleton_subset_iff.mpr n)

theorem legal (n : i ∈ H) (b : i ≠ p) : Shape h {p,i} :=
  inPair w.calm.fix ((w.fiber _).mp n) b

theorem broken (n : i ∈ H) (b : i ≠ p) : Broken B {p,i} :=
  w.calm.broken ((w.pair n).trans subset_union_left) (w.legal n b) (by simp)

theorem twin (n : i ∈ H) (b : i ≠ p) :
    Twin B {p,i} (unitVec K p) (unitVec K i) :=
  pairTwin (w.broken n b) b.symm (w.quiet _ (mem_union_left _ n))

end Tail


end
end FastLDMI.Coast
