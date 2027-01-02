import NR15.Flag.OrderedPaint

/-! Every heavy leg of the chosen color is paid for by a separate
heavy arm. Only the complement contributes excess. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

variable {E G L : Set N}
open Submodule

def count (E : Set N) := #(univ.filter (fun i => i ∈ E))

theorem filtered_span (K : Finset J) (E : Set N) (v : J → N → F)
    (e : ∀ i ∈ E, axis F i ∈ span F (↑(K.image v) : Set (N → F))) :
    count E ≤ #K := by
  let S := univ.filter (fun i => i ∈ E)
  let Y := fun i : ↥S => axis F i.val
  have indep : LinearIndependent F Y := by
    simpa only [Function.comp_def,Pi.basisFun_apply,Y,axis] using
      (Pi.basisFun F N).linearIndependent.comp (fun i : ↥S => i.val) Subtype.val_injective
  have sub : span F (Set.range Y) ≤ span F (↑(K.image v) : Set (N → F)) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact e i.val (mem_filter.mp i.prop).2
  have t := (Submodule.finrank_mono sub).trans
    (finrank_span_finset_le_card (K.image v) (R:=F))
  rw [finrank_span_eq_card indep,Fintype.card_coe] at t
  exact t.trans card_image_le

theorem count_add (h : G ⊆ E) :
    count E = count G + count (E \ G) := by
  let Z := univ.filter (fun i => i ∈ E)
  have e : Z.filter (fun i => i ∈ G) = univ.filter (fun i => i ∈ G) := by
    ext i
    simp [Z]
    exact fun z => h z
  have d : Z.filter (fun i => i ∉ G) = univ.filter (fun i => i ∈ E \ G) := by
    ext i
    simp [Z]
  have u := card_filter_add_card_filter_not (s:=Z) (fun i => i ∈ G)
  rw [e,d] at u
  unfold count
  convert u.symm using 2
  congr 1
  ext
  simp

namespace Segment
variable [Fintype J] (h : Segment o stem v hub arm s E G)
    (full : ∀ i ∈ G, axis F i ∈ span F (Set.range arm))
include h full

theorem arm_count (r : ℤ) : count (shaded G s r) ≤
    #(univ.filter (fun j => arm j ∈ zone F (shaded E s r))) := by
  let K := univ.filter fun j => arm j ∈ zone F (shaded E s r)
  let B := span F (↑(K.image arm) : Set (N → F))
  have d : span F (Set.range arm) ≤ B.comap (mask F (shaded E s r)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change mask F (shaded E s r) (arm j) ∈ B
    by_cases p : arm j ∈ zone F (shaded E s r)
    · rw [on_zone.mp p]
      exact subset_span (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩)
    rw [shade_off (h.colors j) (h.local_arm j) p]
    exact zero_mem _
  apply filtered_span K (shaded G s r) arm
  intro i e
  have m : mask F (shaded E s r) (axis F i) ∈ B := d (full i e.1)
  rwa [mask_axis,ite_eq_left (show i ∈ shaded E s r from ⟨h.inside e.1,e.2⟩)] at m

theorem spare (r : ℤ) :
    finrank F (zone F (shaded E s r)) -
      #(univ.filter (fun j => arm j ∈ zone F (shaded E s r))) ≤
    count (shaded (E \ G) s r) := by
  have e : count (shaded E s r) =
      count (shaded G s r) + count (shaded (E \ G) s r) := by
    rw [count_add (E:=shaded E s r) (G:=shaded G s r)
      (fun _ p => ⟨h.inside p.1,p.2⟩)]
    congr 2
    ext i
    simp [shaded]
    tauto
  have g : finrank F (zone F (shaded E s r)) ≤ count (shaded E s r) := zone_bound F _
  have t := h.arm_count full r
  omega

end Segment
end NR15.Flag.Ordered
