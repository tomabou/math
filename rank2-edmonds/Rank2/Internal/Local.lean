import Rank2.Internal.Basic

/-! Scalar local conditions commute with extension of the ground field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

variable {K L : Type} [Field K] [Field L] {m : ℕ}
    {a : Left m K} {C : Mid m K} {b : Right m K} {s : Support m}
    {i j k l : Fin m} (f : K →+* L)

theorem row_map : row (a.map f) i = (row a i).map f := rfl
theorem col_map : col (b.map f) i = (col b i).map f := rfl
theorem block_map : block (C.map f) i j = (block C i j).map f := rfl

theorem direct_map : direct (a.map f) (b.map f) i = f (direct a b i) := by
  rw [direct,row_map,col_map,← Matrix.map_mul]; rfl
theorem hit_map : hit (a.map f) (C.map f) (b.map f) i j = f (hit a C b i j) := by
  simp only [hit,row_map,block_map,col_map,← Matrix.map_mul,Matrix.map_apply]
theorem triple_map :
    triple (a.map f) (C.map f) (b.map f) i j k = f (triple a C b i j k) := by
  simp only [triple,row_map,block_map,col_map,← Matrix.map_mul,Matrix.map_apply]
theorem quadruple_map :
    quadruple (a.map f) (C.map f) (b.map f) i j k l = f (quadruple a C b i j k l) := by
  simp only [quadruple,row_map,block_map,col_map,← Matrix.map_mul,Matrix.map_apply]
theorem mixed_map : mixed (a.map f) (C.map f) (b.map f) i j = f (mixed a C b i j) := by
  simp only [mixed,hit_map,map_add]
theorem cubic_map : cubic (a.map f) (C.map f) (b.map f) i j = f (cubic a C b i j) := by
  simp only [cubic,triple_map,map_add]
theorem quartic_map :
    quartic (a.map f) (C.map f) (b.map f) i j = f (quartic a C b i j) := by
  simp only [quartic,quadruple_map,map_add]

theorem Single.map (h : Single a C b i) : Single (a.map f) (C.map f) (b.map f) i := by
  constructor <;> simp [hit_map, direct_map,h.first,h.second]

theorem Pair.map (h : Pair a C b i j) : Pair (a.map f) (C.map f) (b.map f) i j := by
  constructor <;> simp [mixed_map, cubic_map, quartic_map,h.ij,h.iij,h.ijj,h.iijj]

theorem Local.map (h : Local a C b s) : Local (a.map f) (C.map f) (b.map f) s :=
  ⟨fun i hi => (h.single i hi).map f, fun i j hij hi hj => (h.pair i j hij hi hj).map f⟩

theorem Active.map (h : Active a b s) : Active (a.map f) (b.map f) s := by
  intro i hi
  constructor
  · rw [row_map, ← Matrix.map_zero f (map_zero f)]
    exact (Matrix.map_injective f.injective).ne (h i hi).1
  · rw [col_map, ← Matrix.map_zero f (map_zero f)]
    exact (Matrix.map_injective f.injective).ne (h i hi).2

theorem Local.mono (h : Local a C b s) {s' : Support m} (hs : s' ≤ s) :
    Local a C b s' :=
  ⟨fun i hi => h.single i (Support.of_true hs hi),
    fun i j hij hi hj => h.pair i j hij (Support.of_true hs hi) (Support.of_true hs hj)⟩

theorem Active.mono (h : Active a b s) {s' : Support m} (hs : s' ≤ s) :
    Active a b s' := fun i hi => h i (Support.of_true hs hi)

end Rank2.Internal
