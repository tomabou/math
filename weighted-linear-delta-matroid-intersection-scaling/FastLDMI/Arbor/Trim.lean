import FastLDMI.Arbor.Surface

/-! # Restricting a layer to a union of whole components -/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V]
  {P : Input V K} {C D : V → Prop} {h i j : V}
  {L M A : Matrix V V K} {x : Bed V K} {y : Store V K}
  {q r : V → ℤ} {e : U → V} {t : Twig V K}

def PartOf (m : V → V) (C D : V → Prop) :=
  (∀ i, D i → C i) ∧ ∀ i j, C i → C j → m i = m j → D i → D j

theorem PartOf.region_eq {m : V → V} (u : PartOf m C D) (p : D i) :
    region D m (m i) = region C m (m i) := by
  ext j
  exact ⟨fun v => ⟨u.1 _ v.1,v.2⟩,fun v => ⟨u.2 _ _ (u.1 _ p) v.1 v.2.symm p,v.2⟩⟩

theorem sub_exterior [Fintype V] [Fintype U] [DecidableEq U] {I : Type} [DecidableEq I] {m : V → I}
    (v : Borderless C L) (u : IsUnit L.det) (s : Span C e) :
    (exterior m L A).submatrix e e =
      exterior (m ∘ e) (L.submatrix e e) (A.submatrix e e) := by
  ext i j
  rw [exterior,exterior,submatrix_apply,of_apply,of_apply]
  simp only [Function.comp_apply]
  split
  · rfl
  exact congrFun (congrFun (v.sub_basis s u (-A)) i) j

variable [Fintype V]

set_option maxHeartbeats 600000 in
theorem Surface.trim (a : Surface P C x L) (u : PartOf x.m C D) :
    Surface P D x L := by
  classical
  refine ⟨fun i h => a.fixed _ (u.1 _ h),fun i h => ?_,
    fun i j p v => a.block _ _ (u.1 _ p) (u.1 _ v),
    fun i j p v => a.price _ _ (u.1 _ p) (u.1 _ v),?_⟩
  · rw [u.region_eq h]; exact a.faces i (u.1 _ h)
  intro W _ _ e s
  let f : W → Subtype C := fun i => ⟨e i,u.1 _ (s.mem i)⟩
  have m : Span (fun i : Subtype C => D i.val) f := by
    refine ⟨fun i j z => s.inj (congrArg Subtype.val z),fun i => s.mem i,fun j p => ?_⟩
    obtain ⟨i,d⟩ := s.fill _ p
    exact ⟨i,Subtype.ext d⟩
  have b : Borderless (fun i : Subtype C => D i.val)
      (L.submatrix (Subtype.val : Subtype C → V) Subtype.val) := by
    intro i j n
    have y := a.block _ _ i.property j.property n
    exact ⟨u.2 _ _ i.property j.property y,u.2 _ _ j.property i.property y.symm⟩
  have k := congrArg (fun A => Matrix.submatrix A f f) (a.contact (Span.subtype C))
  have t := sub_exterior (m := x.m ∘ (Subtype.val : Subtype C → V))
    (A := P.mat.submatrix (Subtype.val : Subtype C → V) Subtype.val) b (a.unit (Span.subtype C)) m
  have v := k.trans t
  simp only [submatrix_submatrix,Function.comp_assoc] at v
  exact v

theorem Forest.trim (a : Forest P C y L) (u : PartOf y.m C D) : Forest P D y L := by
  refine ⟨a.toSurface.trim u,fun i h => ?_⟩
  rw [u.region_eq h]; exact a.stored _ (u.1 _ h)

theorem Surface.between (a : Surface P C x L) (u : C i) (v : C j)
    (b : x.m i = x.m j) : x.B i j = 0 := by
  classical
  let p : Subtype C := ⟨i,u⟩
  let r : Subtype C := ⟨j,v⟩
  have e := congrFun (congrFun (a.contact (Span.subtype C)) p) r
  exact e.trans (if_pos b)

theorem Surface.whole (a : Surface P (fun _ => True) x L) :
    LocalTo x.m L ∧ IsUnit L.det ∧ x.B = exterior x.m L P.mat :=
  ⟨a.localMap (Span.all V),a.unit (Span.all V),a.contact (Span.all V)⟩

end
end FastLDMI.Arbor
