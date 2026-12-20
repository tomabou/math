import LDMI.Sprigs

/-! Transfer an internal witness by restricting the global index
identity to the corresponding cut. The part of the pivot outside the
cut is then adjoined using the separated-minor lemma. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x y i j k h : V} {P J X G F : Finset V}
  {l : V → ℕ} {B : Mat V K}
set_option linter.unusedSectionVars false

theorem xor_cut (U H X Y : Finset V) (inX : X ⊆ H) (inY : Y ⊆ H)
    (e : (U ∩ H) ∆ Y = X) : U ∆ Y = X ∪ (U \ H) := by
  rw [← e]; grind

namespace Shift
variable (a : Shift I r P c l u B)
include a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "H" => r.d.wing I.f c k
local notation "C" => I.f.turn c (r.d.pos ∩ P)
local notation "s" => r.shift I.f c P u B
local notation "Z" => r.S ∪ I.f.real

theorem toggle_inside (hk : k ∈ r.d.pos) (sg : G ⊆ r.d.reals I.f k)
    (sf : F ⊆ r.d.reals I.f k) (e : F.erase y = G.erase x ∆ (P ∩ r.d.reals I.f k)) :
    (I.f.aux r.d.cuts ∪ ((P ∩ Z) ∆ F.erase y)) ∩ H = r.d.internal I.f k G x := by
  have ss : F.erase y ⊆ Z :=
    (erase_subset ..).trans (sf.trans (inter_subset_left.trans subset_union_right))
  have sc : (P ∩ Z) ∆ F.erase y ⊆ Z := by grind
  have old := union_subset a.old.aux_live (sc.trans (union_subset a.old.roots_live a.old.real_live))
  rw [a.old.inter_wing old,e,Dual.internal]
  have dis := a.old.disjoint.mono_left (a.old.lam.sub _ (r.d.pos_sub hk))
  have inS : Disjoint (r.d.inside k) r.S := dis.mono_left (r.d.under _)
  unfold Dual.reals at sg ⊢
  grind

theorem preimage (hk : k ∈ r.d.pos) (sg : G ⊆ r.d.reals I.f k)
    (sf : F ⊆ r.d.reals I.f k) (e : F.erase y = G.erase x ∆ (P ∩ r.d.reals I.f k)) :
    U ∆ ((s).d.internal I.f k F y).image C =
      r.d.internal I.f k G x ∪ (U \ H) := by
  have ss : F.erase y ⊆ Z :=
    (erase_subset ..).trans (sf.trans (inter_subset_left.trans subset_union_right))
  have ss' : F.erase y ⊆ (s).d.inside k :=
    (erase_subset ..).trans ((show F ⊆ (s).d.reals I.f k by rwa [a.reals]).trans inter_subset_right)
  have sub : F.erase y ⊆ (s).live I.f := ss'.trans (a.raw.body hk)
  have leg := union_subset a.aux_live sub
  have id1 : (I.f.aux r.d.pos ∪ F.erase y) ∩ (s).d.inside k =
      (s).d.internal I.f k F y := by
    change _ = (I.f.aux r.d.pos ∩ (s).d.inside k) ∪ F.erase y
    grind
  have m := a.xor_extra ss
  have id2 : (U ∩ H) ∆ ((s).d.internal I.f k F y).image C =
      r.d.internal I.f k G x := by
    rw [← id1,a.inter leg,← xor_inter,m,a.toggle_inside hk sg sf e]
  have small := (Dual.internal_sub (x := x) sg).trans (a.old.body (r.d.pos_sub hk))
  refine xor_cut U H _ _ ?_ ?_ id2
  · intro i hi
    exact (a.old.wing (small hi)).mpr (Dual.internal_sub sg hi)
  rw [← id1,a.inter leg]
  exact inter_subset_right

theorem sprigs : Sprigs I s := by
  intro k hk i hi
  rw [a.reals] at hi
  have old := r.d.pos_sub hk
  obtain ⟨x,hx,G,sg,pg,m,h⟩ := (a.stock.sprigs a.old) k old i hi
  have py : Paired I.f.mate (P ∩ r.d.reals I.f k) := by
    have p := a.real.2.inter (a.old.lam.paired_reals old)
    rwa [show P ∩ I.f.real ∩ r.d.reals I.f k = P ∩ r.d.reals I.f k by
      unfold Dual.reals; grind] at p
  obtain ⟨y,hy,F,sf,pf,mem,e⟩ := toggle_hole a.old.lam.ok hx inter_subset_right py sg pg m
  have snew : F ⊆ (s).d.reals I.f k := by rwa [a.reals]
  refine ⟨y,hy,F,snew,pf,mem,?_⟩
  rw [a.paid_iff ((Dual.internal_sub snew).trans (a.raw.body hk)),a.preimage hk sg sf e]
  have sub := Dual.internal_sub (x := x) sg
  exact a.mixed hk (sub.trans (a.old.body old)) sub h

end Shift

end LDMI
