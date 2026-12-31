import Rank2.Internal.Frame

/-! The local equations force a normalized adjoint pair across a
nonzero edge.  We keep the two feedback offsets explicit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
variable {K L : Type} [Field K] [Field L] {m : ℕ} {s : Support m}
    {a : Left m K} {b : Right m K} {C : Mid m K} {F G : Frames m K}
    {W : Cells m K} {i j : Fin m}

def delta (W : Cells m K) (i : Fin m) : K := W i i 1 1 - W i i 0 0

def defect (W : Cells m K) (i j : Fin m) : K :=
  W i j 1 1 - (W j i 0 0 + delta W i)

def skewDefect (W : Cells m K) (i j : Fin m) : K :=
  (W i j 0 1 - W j j 0 1) + (W j i 0 1 - W i i 0 1)

structure Balanced (W : Cells m K) (s : Support m) : Prop where
  diag : ∀ i, s i = true → W i i 1 0 = 0
  skew : ∀ i j, s i = true → s j = true → W j i 1 0 = - W i j 1 0
  equal : ∀ i j, s i = true → s j = true → defect W i j = 0
  cancel : ∀ i j, s i = true → s j = true → skewDefect W i j = 0

def Complete (a : Left m K) (C : Mid m K) (b : Right m K) (s : Support m) : Prop :=
  ∀ i j, i ≠ j → s i = true → s j = true → Internal.hit a C b i j ≠ 0

theorem Framed.diag (h : Framed a b s F G) (hl : Local a C b s) (hi : s i = true) :
    cells F C G i i 1 0 = 0 := by
  rw [← h.hit C hi hi]
  exact (hl.single _ hi).second

theorem Framed.skew (h : Framed a b s F G) (hl : Local a C b s)
    (hi : s i = true) (hj : s j = true) :
    cells F C G j i 1 0 = -cells F C G i j 1 0 := by
  by_cases e : i = j
  · subst j; simp [h.diag hl hi]
  rw [← h.hit C hi hj,← h.hit C hj hi]
  exact eq_neg_of_add_eq_zero_right (hl.pair i j e hi hj).ij

theorem Framed.cubic (h : Framed a b s F G) (hl : Local a C b s)
    (hi : s i = true) (hj : s j = true) :
    Internal.cubic a C b i j = -cells F C G i j 1 0 * defect (cells F C G) i j := by
  rw [Internal.cubic,h.triple C hi hi hj,h.triple C hi hj hi,h.triple C hj hi hi]
  simp only [defect,delta,Matrix.mul_apply,Fin.sum_univ_two,h.diag hl hi,h.skew hl hi hj]
  ring

theorem Framed.edge_equal (h : Framed a b s F G) (hl : Local a C b s)
    (hi : s i = true) (hj : s j = true) (he : Internal.hit a C b i j ≠ 0) :
    defect (cells F C G) i j = 0 := by
  have hij : i ≠ j := by rintro rfl; exact he (hl.single _ hi).second
  rw [h.hit C hi hj] at he
  have e := (hl.pair i j hij hi hj).iij
  rw [h.cubic hl hi hj] at e
  exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr he)

theorem Framed.quartic (h : Framed a b s F G) (hl : Local a C b s)
    (hi : s i = true) (hj : s j = true)
    (hij : defect (cells F C G) i j = 0) (hji : defect (cells F C G) j i = 0) :
    Internal.quartic a C b i j =
      (cells F C G i j 1 0)^2 * skewDefect (cells F C G) i j := by
  rw [Internal.quartic, h.quadruple C hi hi hj hj, h.quadruple C hi hj hi hj,
    h.quadruple C hi hj hj hi, h.quadruple C hj hi hi hj,
    h.quadruple C hj hi hj hi, h.quadruple C hj hj hi hi]
  rw [defect,sub_eq_zero] at hij hji
  simp only [skewDefect,Matrix.mul_apply,Fin.sum_univ_two,h.diag hl hi,h.diag hl hj,
    h.skew hl hi hj,hij,hji,delta]
  ring

theorem Framed.edge_cancel (h : Framed a b s F G) (hl : Local a C b s)
    (hi : s i = true) (hj : s j = true) (he : Internal.hit a C b i j ≠ 0) :
    skewDefect (cells F C G) i j = 0 := by
  have hij : i ≠ j := by rintro rfl; exact he (hl.single _ hi).second
  have hf : Internal.hit a C b j i ≠ 0 := by
    rw [h.hit C hj hi,h.skew hl hi hj,← h.hit C hi hj]
    exact neg_ne_zero.mpr he
  have e := (hl.pair i j hij hi hj).iijj
  rw [h.quartic hl hi hj (h.edge_equal hl hi hj he) (h.edge_equal hl hj hi hf)] at e
  rw [h.hit C hi hj] at he
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ he)

theorem Framed.balanced (h : Framed a b s F G) (hl : Local a C b s)
    (hc : Complete a C b s) : Balanced (cells F C G) s := by
  refine ⟨fun _ hi => h.diag hl hi, fun _ _ hi hj => h.skew hl hi hj, ?_, ?_⟩
  · intro i j hi hj
    by_cases hij : i = j
    · subst j; simp [defect,delta]
    exact h.edge_equal hl hi hj (hc i j hij hi hj)
  · intro i j hi hj
    by_cases hij : i = j
    · subst j; simp [skewDefect]
    exact h.edge_cancel hl hi hj (hc i j hij hi hj)

def mapFrames (f : K →+* L) (F : Frames m K) : Frames m L := fun i => (F i).map f

theorem Framed.map (h : Framed a b s F G) (f : K →+* L) :
    Framed (a.map f) (b.map f) s (mapFrames f F) (mapFrames f G) := by
  constructor
  · intro i hi
    simp only [mapFrames,← Matrix.map_mul,h.inv i hi, Matrix.map_one f (map_zero f) (map_one f)]
  · intro i hi p; simp only [mapFrames,Matrix.map_apply,h.input i hi]
  · intro i hi p; simp only [mapFrames,Matrix.map_apply,h.output i hi]

theorem cells_map (f : K →+* L) : cells (mapFrames f F) (C.map f) (mapFrames f G) i j =
    (cells F C G i j).map f := by
  simp only [cells,mapFrames,block_map,Matrix.map_mul]

theorem Balanced.map (h : Balanced (cells F C G) s) (f : K →+* L) :
    Balanced (cells (mapFrames f F) (C.map f) (mapFrames f G)) s := by
  constructor
  · intro i hi; simp only [cells_map,Matrix.map_apply,h.diag i hi,map_zero]
  · intro i j hi hj; simp only [cells_map,Matrix.map_apply,h.skew i j hi hj,map_neg]
  · intro i j hi hj
    simpa only [defect,delta,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
      using congrArg f (h.equal i j hi hj)
  · intro i j hi hj
    simpa only [skewDefect,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
      using congrArg f (h.cancel i j hi hj)

end Rank2.Internal
