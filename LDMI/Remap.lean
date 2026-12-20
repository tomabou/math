import LDMI.Eliminate
import LDMI.Reindex

/-! Set identities for simultaneous pivot and removal of replaced
coordinates. They apply to the full auxiliary set and to every prefix. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J L X Y : Finset V}
  {l : V → ℕ}
set_option linter.unusedSectionVars false

theorem Boost.aux_used (a : Boost I r P) (sub : J ⊆ r.d.cuts) :
    I.f.aux (J ∩ P) = I.f.aux J ∩ P := by
  ext i
  simp only [a.old.lam.ok.aux_iff,mem_inter]
  by_cases v : I.f.mate i ∈ J
  · have e := a.bud_iff (sub v)
    rw [a.old.lam.ok.inv] at e
    tauto
  · tauto

theorem Boost.aux_unused (a : Boost I r P) (sub : J ⊆ r.d.cuts) :
    I.f.aux (J \ P) = I.f.aux J \ P := by
  rw [show J \ P = J \ (J ∩ P) by grind,
    a.old.lam.ok.aux_sdiff (sub.trans a.old.lam.bank)
      (inter_subset_left.trans (sub.trans a.old.lam.bank)),a.aux_used sub]
  grind

theorem Prepared.aux_unused_pos (g : Prepared I r P) :
    I.f.aux (r.d.pos \ P) = I.f.aux r.d.cuts \ P := by
  have sub : r.d.pos \ P = r.d.cuts \ P := by
    ext k; simp only [mem_sdiff,Dual.mem_pos]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,g.positive k h.1 h.2⟩,h.2⟩⟩
  rw [sub,g.aux_unused (Subset.refl _)]

theorem Ordinary.live_eq (_g : Ordinary I r) :
    r.live I.f = I.f.aux r.d.cuts ∪ (r.S ∪ I.f.real) := by
  unfold State.live Frame.live Frame.core
  grind

namespace Full
variable (a : Full I r P c l u)
include a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "C" => I.f.turn c (r.d.pos ∩ P)
local notation "T" => I.f.aux r.d.cuts
local notation "Z" => r.S ∪ I.f.real

theorem spare : Disjoint ((I.f.aux (r.d.pos ∩ P)).image c) (r.live I.f) := by
  refine disjoint_left.mpr ?_
  intro i hi m
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact a.mir.free j (I.f.aux_mono a.bank hj) (a.old.space m)

theorem pos_aux : I.f.aux r.d.pos ⊆ r.live I.f :=
  (I.f.aux_mono r.d.pos_sub).trans a.old.aux_live

theorem turn_plain (hi : i ∈ Z) : C i = i := by
  rw [a.mir.turn (a.old.space (by rw [a.old.live_eq]; exact mem_union_right _ hi)) a.bank]
  apply if_neg
  exact fun h => disjoint_left.mp a.old.avail
    (I.f.aux_mono (inter_subset_left.trans r.d.pos_sub) h) hi

theorem image_plain (sub : X ⊆ Z) : X.image C = X := by
  exact (image_congr (g := id) (fun _ hi => a.turn_plain (sub hi))).trans image_id

theorem aux_image (sub : J ⊆ r.d.pos) :
    (I.f.aux J).image C = (I.f.aux J \ P) ∪ (I.f.aux (J ∩ P)).image c := by
  have sub' := I.f.aux_mono sub
  rw [a.mir.turn_image ((sub'.trans a.pos_aux).trans a.old.space) a.bank,
    a.aux_used r.d.pos_sub,a.aux_used (sub.trans r.d.pos_sub),
    show I.f.aux J \ (I.f.aux r.d.pos ∩ P) = I.f.aux J \ P by grind,
    show I.f.aux J ∩ (I.f.aux r.d.pos ∩ P) = I.f.aux J ∩ P by grind]

theorem xor_aux (sub : J ⊆ r.d.pos) :
    U ∆ (I.f.aux J).image C = I.f.aux (J \ P) ∪ (I.f.wide c P ((r.d.pos \ J) ∩ P)) := by
  have eq : (r.d.pos \ J) ∩ P = (r.d.pos ∩ P) \ (J ∩ P) := by grind
  have h : J ∩ P ⊆ r.d.pos ∩ P := inter_subset_inter sub (Subset.refl P)
  have q : (I.f.aux (J ∩ P)).image c ⊆ (I.f.aux (r.d.pos ∩ P)).image c := image_mono c (I.f.aux_mono h)
  have dis := a.spare.mono_right a.sub
  have aux := a.spare.mono_right ((I.f.aux_mono sub).trans a.pos_aux)
  rw [a.aux_image sub,eq,Frame.wide,Frame.wide,
    a.old.lam.ok.aux_sdiff a.bank (h.trans a.bank),image_sdiff _ _ a.mir.inv.injective,
    a.aux_unused (sub.trans r.d.pos_sub)]
  grind

theorem xor_total :
    U ∆ (I.f.aux r.d.pos).image C = T ∪ (P ∩ Z) := by
  rw [a.xor_aux (Subset.refl _),a.aux_unused_pos,Finset.sdiff_self,empty_inter,Frame.wide_empty]
  have sub := a.sub
  rw [a.old.live_eq] at sub
  grind

theorem xor_extra (sub : X ⊆ Z) :
    U ∆ (I.f.aux r.d.pos ∪ X).image C = T ∪ ((P ∩ Z) ∆ X) := by
  rw [image_union,a.image_plain sub]
  have dis := a.old.avail
  have no : Disjoint ((I.f.aux r.d.pos).image C) X := by
    rw [a.aux_image (Subset.refl _)]
    refine disjoint_union_left.mpr ⟨dis.mono (sdiff_subset.trans (I.f.aux_mono r.d.pos_sub)) sub,?_⟩
    exact a.spare.mono_right (sub.trans (by rw [a.old.live_eq]; exact subset_union_right))
  rw [← xor_union no,← symmDiff_assoc,a.xor_total]
  grind

theorem xor_prefix (n : ℕ) :
    U ∆ (I.f.aux (r.d.pos.filter fun i => l i < n)).image C =
      I.f.aux ((r.d.pos.filter fun i => l i < n) \ P) ∪ I.f.wide c P (r.d.tail l n ∩ P) := by
  rw [a.xor_aux (filter_subset ..)]
  have eq : r.d.pos \ (r.d.pos.filter fun i => l i < n) = r.d.tail l n := by
    ext; simp only [mem_sdiff,mem_filter,Dual.mem_tail]; grind
  rw [eq]

end Full
end LDMI
