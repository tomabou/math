import NR53.Switch
import NR53.Replacement

/-! Extend the entire input, including its unused padding, by the
current basis. This makes the update work even with arbitrary data
outside the specified columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Elim
variable {F : Type} [Field F] {r p b : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r}
  {a a' : Roster} {o : Order J S a} {q : Order K T a'}
namespace Swap

section
variable [DecidableEq F] {x : Input F} {u v : Answer}
  {h : Order (pairsAt x u) (unitsAt x u) a}
  {j : Order (pairsAt x v) (unitsAt x v) a'}

def here (w : ℕ) (i : Fin r) : Fin (w+r) := ⟨w+i.val,by omega⟩

def early (r : ℕ) (i : Fin p) : Fin (p+r) := ⟨i.val,by omega⟩

def extend (x : Input F) (a : Roster) := appendId x.rows (spanSize x) (coords x a)

def layout (x : Input F) (a : Roster) :=
  block x.rows x.rows (basic x a) * block x.rows (spanSize x+x.rows) (extend x a)

theorem later (h : Order (pairsAt x u) (unitsAt x u) a) :
    (layout x a).submatrix id (here (spanSize x)) = base x.matrix h.basisOrder := by
  rw [layout,submatrix_mul _ _ id id _ Function.bijective_id,submatrix_id_id,basic_spec x h]
  suffices (block x.rows (spanSize x+x.rows) (extend x a)).submatrix id
      (here (spanSize x)) = 1 by rw [this,mul_one]
  ext i j
  change appendId x.rows (spanSize x) (coords x a) i.val (spanSize x + j.val) = _
  rw [append_right,one_apply]; by_cases e : i = j
  · rw [e]
  · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem known (h : Order (pairsAt x u) (unitsAt x u) a)
    (good : Completed x.matrix (pairsAt x u) (unitsAt x u)) :
    Chart (layout x a) (here (spanSize x)) (block x.rows (spanSize x+x.rows) (extend x a)) := by
  constructor
  · rw [later h];exact base_unit good _
  · rw [later h,layout,basic_spec x h]

theorem coord_id (h : Order (pairsAt x u) (unitsAt x u) a)
    (good : Completed x.matrix (pairsAt x u) (unitsAt x u)) :
    block x.rows (spanSize x) (coords x a) =
      (base x.matrix h.basisOrder)⁻¹ * block x.rows (spanSize x) x.2.1 := by
  obtain ⟨ok,inv⟩ := invert_spec x.rows (basic x a)
  rw [basic_spec x h] at ok inv
  unfold coords spanSize
  rw [block_wide,inv (ok.mpr (base_unit good h.basisOrder))]

theorem earlier (h : Order (pairsAt x u) (unitsAt x u) a)
    (good : Completed x.matrix (pairsAt x u) (unitsAt x u)) :
    (layout x a).submatrix id (early x.rows) = block x.rows (spanSize x) x.2.1 := by
  have t : (block x.rows (spanSize x+x.rows) (extend x a)).submatrix id (early x.rows) =
      block x.rows (spanSize x) (coords x a) := by
    ext i j;exact append_left _ i.isLt j.isLt
  rw [← (known h good).pick,later h,t,coord_id h good,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (base_unit good _)),Matrix.one_mul]

end

/-! Place exactly the entering real columns in the holes left by
the outgoing axes. Reordering produces the new basis. -/
section
variable [DecidableEq F] {x : Input F} {u v : Answer}
  {h : Order (pairsAt x u) (unitsAt x u) a}
  {j : Order (pairsAt x v) (unitsAt x v) a'}
  (g : Switch h j b)

section

omit [Field F] [DecidableEq F] in
theorem fits (k : Fin b) : axisId (g.entered k) < spanSize x := by
  obtain ⟨⟨i,c⟩,d⟩ := g.real k
  rw [d,axisId,spanSize]
  cases c <;> simp [leg] <;> omega

def selected (k : Fin b) : Fin (spanSize x + x.rows) :=
  early x.rows ⟨_,fits g k⟩

def after (i : Fin x.rows) : Fin (spanSize x + x.rows) :=
  if d : i ∈ missing h (pairsAt x v) (unitsAt x v)
    then selected g (g.fromList i d) else here (spanSize x) i

omit [Field F] [DecidableEq F] in
theorem changed : Chart.Changed (here (spanSize x)) (after g) g.remove (selected g) := by
  constructor
  · intro k
    have d := g.left.member k
    rw [after,dite_eq_left d,g.left.inj (g.fromList_eq _ d)]
  · intro i w
    rw [after,dite_eq_right (mt (g.left.range _).mp w)]

theorem picks (good : Completed x.matrix (pairsAt x u) (unitsAt x u)) (i l : Fin x.rows) :
    layout x a i (after g l) = ground x.matrix (g.destination l) i := by
  by_cases d : l ∈ missing h (pairsAt x v) (unitsAt x v)
  · obtain ⟨k,rfl⟩ := (g.left.range l).mp d
    rw [(changed g).1,g.enters]
    have z := congrArg (fun M => M i (⟨_,fits g k⟩ : Fin (spanSize x))) (earlier h good)
    change layout x a i (selected g k) = x.2.1 i.val (axisId (g.entered k)) at z
    rw [z]
    obtain ⟨⟨c,b⟩,w⟩ := g.real k
    rw [w];rfl
  · rw [g.stays l d,after,dite_eq_right d]
    exact congrArg (fun M => M i l) (later h)

theorem reordered (good : Completed x.matrix (pairsAt x u) (unitsAt x u))
    {f : Equiv.Perm (Fin x.rows)} (e : ∀ i, g.destination (f i) = old j.basisOrder i) :
    ((layout x a).submatrix id (after g)).submatrix id f = base x.matrix j.basisOrder := by
  ext i l
  change layout x a i (after g (f l)) = ground x.matrix (old j.basisOrder l) i
  rw [picks g good,e]

theorem invertible (good : Completed x.matrix (pairsAt x u) (unitsAt x u))
    (next : Completed x.matrix (pairsAt x v) (unitsAt x v)) :
    IsUnit ((layout x a).submatrix id (after g)) := by
  obtain ⟨f,e⟩ := g.aligned
  have w := base_unit next j.basisOrder
  rw [← reordered g good e,← linearIndependent_cols_iff_isUnit] at w
  rw [← linearIndependent_cols_iff_isUnit]
  have z := w.comp _ f.symm.injective
  let M := (layout x a).submatrix id (after g)
  have t : (M.submatrix id f).col ∘ f.symm = M.col := by
    funext i l
    change M l (f (f.symm i)) = M l i
    rw [Equiv.apply_symm_apply]
  rw [← t];exact z

end

/-! Recompute-free chart update. The final array agrees with a
fresh computation, including every padding entry. -/
theorem reordered_chart (good : Completed x.matrix (pairsAt x u) (unitsAt x u))
    (next : Completed x.matrix (pairsAt x v) (unitsAt x v))
    {f : Equiv.Perm (Fin x.rows)} (y : ∀ i, g.destination (f i) = old j.basisOrder i)
    (Y : Grid F)
    (c : Chart (layout x a) (after g) (block x.rows (spanSize x+x.rows) Y)) :
    (block x.rows (spanSize x+x.rows) Y).submatrix f (early x.rows) =
      block x.rows (spanSize x) (coords x a') := by
  have w := c.pick (early x.rows)
  rw [earlier h good] at w
  have z := congrArg (fun L : Matrix (Fin x.rows) (Fin (spanSize x)) F =>
      L.submatrix id id) w
  rw [submatrix_mul _ _ id f id f.bijective,submatrix_id_id,reordered g good y] at z
  have t : base x.matrix j.basisOrder *
      (block x.rows (spanSize x+x.rows) Y).submatrix f (early x.rows) =
      block x.rows (spanSize x) x.2.1 := z
  rw [coord_id j next,← t,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (base_unit next _)),Matrix.one_mul]

abbrev Plan := Ids × Mem ℕ × Mem ℕ

def reorder (r p w : ℕ) (a' : Roster) (back : Mem ℕ) (Y : Grid F) :=
  rectangle r w (fun i => Y (back (basisId p a' i)))

def applyPlan (r p w : ℕ) (a' : Roster) (l : Plan) (Y : Grid F) :=
  let Z := Chart.update r (w+r) l.1.1 (appendId r w Y) l.1.2 l.2.1
  reorder r p w a' l.2.2 Z.2

theorem apply_ok (good : Completed x.matrix (pairsAt x u) (unitsAt x u))
    (next : Completed x.matrix (pairsAt x v) (unitsAt x v))
    {d d' : Ids} (l : d.1 = b) (e : Chart.Points d.2 g.remove)
    (m : d'.1 = b) (c : Chart.Points d'.2 g.put) :
    let E := insertions x.pairs a' d'
    let B := Refine.last (replace x.pairs a v E (Refine.last d.2 d.1)) x.rows
    applyPlan x.rows x.pairs (spanSize x) a' (d,E,B) (coords x a) = coords x a' := by
  let E := insertions x.pairs a' d'
  have pe : Chart.Points E (selected g) := entering g m c
  obtain ⟨ok,spec⟩ := Chart.update_spec _ (known h good) e pe g.left.inj (changed g)
  obtain ⟨f,y⟩ := g.aligned
  have w := reordered_chart g good next y _ (spec (ok.mpr (invertible g good next)))
  dsimp only [applyPlan,reorder]
  rw [l]
  unfold coords wide
  apply rectangle_congr
  intro i s hi hs
  have z := backwards g l e m c y ⟨i,hi⟩
  dsimp only at z
  rw [l] at z
  rw [z]
  have t := congrArg (fun M => M ⟨i,hi⟩ ⟨s,hs⟩) w
  change _ = coords x a' i s at t
  exact t.trans (rectangle_in _ hi hs)

end

end Swap

end NR53.Ordinary
