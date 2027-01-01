import FastLDMI.Arms.Restore.Dimension

/-! # Physical data for a successful pivot

The indexed set T covers the table, except for the two final axes U.
M contains just the blocks used by this pivot. F contains the two
selected singleton sources. D comprises F, U and the selected packets.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}


def selected (D : Finset V) (X : Site V K) := X.zone ∩ D

structure Cut (h : V → V) (B : Matrix V V K) (S D F U : Finset V)
    (A : I → Site V K) (T M : Finset I) : Prop extends Network h B S A T where
  last : U ⊆ S
  full : S ⊆ U ∪ T.biUnion (fun i => (A i).zone)
  domain : D ⊆ F ∪ S
  sep : Disjoint S F
  count : F.card = U.card
  ends : ∀ i ∈ U, ∀ j ∈ U, h i = h j
  start : F ⊆ D
  finish : U ⊆ D
  outside : ∀ i ∈ T, Disjoint U (A i).zone
  close : ∀ i ∈ T, ∀ l ∈ U, (A i).off (B l)
  via : M ⊆ T
  touched : ∀ i ∈ T, i ∈ M ↔ (selected D (A i)).Nonempty
  used : ∀ i ∈ M, Used h B (A i) (selected D (A i))
  regular : Reg B D

noncomputable def chosen (B : Matrix V V K) (D : Finset V) (X : Site V K) :=
  echo B (selected D X) X.normal

noncomputable def columns (B : Matrix V V K) (D U : Finset V)
    (A : I → Site V K) (M : Finset I) : (↥U ⊕ ↥M) → V → K
  | .inl j => Star.unitVec K j.val
  | .inr i => chosen B D (A i.val)

noncomputable def heads (B : Matrix V V K) (D U : Finset V)
    (A : I → Site V K) (M : Finset I) :=
  Set.range (columns B D U A M)

def conditions (D F : Finset V) (A : I → Site V K) (M : Finset I) :
    (↥F ⊕ ↥M) → V → K
  | .inl j => Star.unitVec K j.val
  | .inr i => piece (selected D (A i.val)) (A i.val).normal

omit [Fintype V] in
theorem unit_supp (m : l ∈ D) : Supp D (Star.unitVec K l) := by
  intro i h
  have p : i ≠ l := fun a => h (a.symm ▸ m)
  simp [p]

omit [DecidableEq I] in
theorem unit_column (a : Alt B) (l : V) :
    B *ᵥ Star.unitVec K l = (-1 : K) • B l := by
  ext i
  change B i ⬝ᵥ Star.unitVec K l = _
  rw [Star.dot_unit,a.skew i l,Pi.smul_apply,smul_eq_mul,neg_one_mul]

namespace Cut
variable (p : Cut h B S D F U A T M)
include p

omit [DecidableEq I] in
theorem section_clean (m : i ∈ T) : Clean h B (A i).zone :=
  p.clean.restrict (p.sub _ m) (p.active _ m).whole

omit [DecidableEq I] in
theorem line (m : i ∈ M) :
    flat B (selected D (A i)) (A i).normal (chosen B D (A i)) :=
  ((p.used _ m).packet.broken (p.section_clean (p.via m))).flat _

omit [DecidableEq I] in
theorem interior (m : i ∈ M) : (A i).inside (chosen B D (A i)) :=
  Site.Active.inside inter_subset_left (p.line m)

omit [DecidableEq I] in
theorem present (m : i ∈ M) : chosen B D (A i) ≠ 0 := by
  obtain ⟨r,u⟩ := (p.used _ m).test
  have g := ((p.used _ m).packet.broken (p.section_clean (p.via m))).signal (A i).normal r
  exact fun n => g.mp u (by change r ⬝ᵥ chosen B D (A i) = 0;rw [n,dotProduct_zero])

theorem independent : Separate D (columns B D U A M) := by
  constructor
  · rintro (l|i)
    · exact unit_supp (p.finish l.property)
    exact (p.line i.property).1.1.mono inter_subset_right
  rintro (l|i)
  · refine ⟨l.val,by simp [columns],?_⟩
    rintro (k|j) n
    · have y : l.val ≠ k.val := fun a => n (congrArg Sum.inl (Subtype.ext a))
      simp [columns,y]
    exact (p.interior j.property).1 _ (disjoint_left.mp
      (p.outside _ (p.via j.property)) l.property)
  obtain ⟨v,t⟩ := Function.ne_iff.mp (p.present i.property)
  have g : v ∈ (A i.val).zone := by_contra (fun z => t ((p.interior i.property).1 _ z))
  refine ⟨v,t,?_⟩
  rintro (k|j) n
  · have y : v ≠ k.val := fun a =>
      disjoint_left.mp (p.outside _ (p.via i.property)).symm g (a.symm ▸ k.property)
    simp [columns,y]
  have b : i.val ≠ j.val := fun a => n (congrArg Sum.inr (Subtype.ext a))
  exact (p.interior j.property).1 _ (disjoint_left.mp
    (p.disjoint _ (p.via i.property) _ (p.via j.property) b) g)

theorem supported {v : V → K} (e : v ∈ heads B D U A M) : Supp D v := by
  obtain ⟨j,rfl⟩ := e
  exact p.independent.sub _

end Cut
end FastLDMI.Arms.Restore
