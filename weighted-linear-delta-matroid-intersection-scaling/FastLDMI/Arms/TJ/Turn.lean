import FastLDMI.Arms.TJ.Request

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TJ
open Polar TF
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {r x y g : V → K}
    {X Y : Site V K} {P L R : List (Site V K)} {i j d : V} {n : ℕ}
    {F : Book V K n} {f : Site V K → V} {a : K}


def pivotAt (X : Site V K) (d : V) : Site V K :=
  ⟨X.zone,d,(X.normal d)⁻¹ • X.normal⟩

def turns (f : Site V K → V) (X : Site V K) := pivotAt X (f X)

structure Turn (X : Site V K) (d : V) : Prop where
  mem : d ∈ X.zone
  nz : X.normal d ≠ 0

omit [DecidableEq V] in
theorem rescale (z : a ≠ 0) (b : KernelTest B s x y) : KernelTest B s (a • x) y := by
  intro v c d m k l g
  rw [smul_dotProduct,smul_eq_mul] at k
  have q := (mul_eq_zero.mp k).resolve_left z
  obtain ⟨e,w,i⟩ := b v (c*a) d m q l (by intro j n;rw [g _ n,smul_smul])
  exact ⟨e,(mul_eq_zero.mp w).resolve_right z,i⟩

namespace Turn
variable (b : Turn X d)
include b

omit [Fintype V] [DecidableEq V] in
theorem off (n : X.pivot ∈ X.zone) (o : X.normal X.pivot = 1) :
    (pivotAt X d).off r ↔ X.off r := by
  change (∀ i ∈ X.zone, r i = r d * ((X.normal d)⁻¹ * X.normal i)) ↔ _
  constructor
  · intro h i m
    rw [h i m,h X.pivot n,o,mul_one,mul_assoc]
  intro h i m
  rw [h i m,h _ b.mem,mul_assoc,mul_inv_cancel_left₀ b.nz]

omit [DecidableEq V] in
theorem inside : (pivotAt X d).inside r ↔ X.inside r := by
  simp only [Site.inside,pivotAt,smul_dotProduct,smul_eq_mul,mul_eq_zero,
    inv_eq_zero,b.nz,false_or]

omit [DecidableEq V] in
theorem test : KernelTest B s (pivotAt X d).normal r ↔ KernelTest B s X.normal r := by
  refine ⟨fun y => ?_,rescale (inv_ne_zero b.nz)⟩
  simpa [pivotAt,smul_smul,b.nz] using rescale b.nz y

omit [DecidableEq V] in
theorem hit_iff : hit h B s (pivotAt X d).normal r ↔ hit h B s X.normal r := by
  unfold hit; simp only [b.test]

omit [DecidableEq V] in
theorem active (x : X.Active h B) : (pivotAt X d).Active h B :=
  ⟨x.whole,b.mem,inv_mul_cancel₀ b.nz,fun _ n =>
    b.hit_iff.mpr (x.power _ (mt (b.off x.mem x.one).mpr n))⟩

end Turn


end
end FastLDMI.Arms.TJ
