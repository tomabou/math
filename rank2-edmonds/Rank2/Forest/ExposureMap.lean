import Rank2.Forest.ExposureShift

/-! Passage to an extension field at the old point. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {E : Mat2 K} {f : K →+* L}

def Pivot (a : Left m K) (C : Mid m K) (b : Right m K) (x r : Fin m) :=
  (raw a C b x r)⁻¹ * raw a C b x r = 1

theorem raw_map (f : K →+* L) (i j : Fin m) :
    raw (a.map f) (C.map f) (b.map f) i j = (raw a C b i j).map f := by
  ext p q
  rcases p with p|⟨⟩ <;> rcases q with q|⟨⟩
  · rfl
  · rfl
  · rfl
  · exact (map_zero f).symm

theorem pad_map (f : K →+* L) (E : Mat2 K) : pad (E.map f) = (pad E).map f := by
  ext p q
  rcases p with p|⟨⟩ <;> rcases q with q|⟨⟩
  · rfl
  all_goals exact (map_zero f).symm

theorem Pivot.left (h : Pivot a C b x r) (f : K →+* L) :
    ((raw a C b x r)⁻¹).map f * (raw a C b x r).map f = 1 := by
  unfold Pivot at h
  rw [← Matrix.map_mul,h,Matrix.map_one f (map_zero f) (map_one f)]

theorem Pivot.map (h : Pivot a C b x r) (f : K →+* L) :
    Pivot (a.map f) (C.map f) (b.map f) x r := by
  unfold Pivot
  rw [raw_map,Matrix.inv_eq_left_inv (h.left f)]
  exact h.left f

theorem mapped_eq {I J : Type} {X Y : Matrix I J K} (f : K →+* L) :
    X.map f = Y.map f ↔ X = Y := by
  refine ⟨fun h => ?_,by rintro rfl;rfl⟩
  ext p q
  exact f.injective (congrFun (congrFun h p) q)

theorem mapped_ne {I J : Type} {X : Matrix I J K} (f : K →+* L) (h : X ≠ 0) :
    X.map f ≠ 0 := by
  rw [← Matrix.map_zero f (map_zero f),Ne,mapped_eq]
  exact h

theorem Pivot.mapped (h : Pivot a C b x r) (f : K →+* L) :
    Fault (a.map f) (C.map f) (b.map f) x r u t (E.map f) ↔
      Fault a C b x r u t E := by
  simp only [Fault,raw_map,pad_map,Matrix.inv_eq_left_inv (h.left f),
    ← Matrix.map_mul,← Matrix.map_sub f (map_sub f),mapped_eq]

theorem Pivot.transmit (h : Pivot a C b x r) (f : K →+* L) :
    Fault (a.map f) (C.map f) (b.map f) x r u t 0 ↔ Fault a C b x r u t 0 := by
  simpa only [Matrix.map_zero f (map_zero f)] using h.mapped (u := u) (t := t) (E := 0) f

theorem edge_iff (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)) :
    (system hl ha).edge i j ↔ hit a C b i j ≠ 0 := by
  rw [(hl.framed ha).hit C (i := i) (j := j) rfl rfl]
  rfl

theorem pivot (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (he : (system hl ha).edge x r) : Pivot a C b x r :=
  raw_left (hl.framed ha) rfl rfl ((edge_iff hl ha).mp he)

theorem fits_iff (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (he : (system hl ha).edge x r) :
    (system hl ha).Fits x r u t ↔ Fault a C b x r u t 0 ∧ Fault a C b r x t u 0 :=
  both_iff (hl.framed ha) rfl rfl rfl rfl ((edge_iff hl ha).mp he)
    ((edge_iff hl ha).mp ((system hl ha).symm he))

end Rank2.Expose

