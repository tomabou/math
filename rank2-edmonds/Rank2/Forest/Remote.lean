import Rank2.Forest.Cross

/-!
# A probe with both support points outside the tree

Use both displacements in the same function field. After the first
step, regularity of the sum gives regularity of the second displacement.
A remaining nonzero observation forces a change of the input line at
one of the two steps.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Pencil Transfer

variable {m : ℕ} {K L : Type} [Field K] [Field L] {B : Support m} {T : Tree B}
    {C S X : Mid m K} {π : Left m K} {b c d : Right m K} {j s : Fin m} {t : Fin m → K}

theorem Coherent.trans (h : Coherent B b c) (k : Coherent B c d) : Coherent B b d := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨y*x,fun i hi => by rw [hy _ hi,hx _ hi,smul_smul]⟩

theorem Along.map {v : Vec K} (h : Along B b C j v) (f : K →+* L) :
    Along B (b.map f) (C.map f) j (v.map f) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨f x,fun i hi => ?_⟩
  rw [block_map,col_map,← Matrix.map_mul,hx i hi]
  ext p q
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem col_map_ne_zero (h : col b j ≠ 0) (f : K →+* L) : col (b.map f) j ≠ 0 := by
  rw [col_map]
  intro hz
  apply h
  ext i u
  apply f.injective
  rw [Matrix.zero_apply,map_zero]
  exact congrArg (fun v : Vec L => v i u) hz

theorem first_coherent (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (h : ¬Found T b C j t) :
    Coherent B (b.map (liftHom m K)) (newB C b t j) := by
  let f := liftHom m K
  have h₁ := (primary_along ho hl hj h).map f
  have h₂ := (secondary_along ho hl hj h).map f
  have hr : Resolves (C.map f) (dx t j • pin j) (atOne C t j) := by
    rw [← dx_pin]
    exact of_regular (displacement_regular _ _ _)
  refine gate_coherent ?_ (col_map_ne_zero hj f) hr
  rintro (e|e)
  · exact e h₁
  · apply e
    rw [block_map,col_map,← Matrix.map_mul]
    exact h₂

theorem advance_input {W Y Z : Mid m K} (hs : Resolves C X S)
    (hw : Resolves (advance C S) Y W) (hz : Resolves C (X+Y) Z) (b : Right m K) :
    moveR C Z b = moveR (advance C S) W (moveR C S b) := by
  rw [← hz.res_eq,(hs.compose hw).res_eq]
  simp only [moveR,advance,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  abel

theorem pair_dx (t : Fin m → K) {s j : Fin m} (hne : s ≠ j) :
    displacement (pairMask s j) t = displacement (onePoint s) t + dx t j • pin j := by
  rw [← dx_pin,← scales_disp,← scales_disp,← scales_disp,← scales_add]
  congr 1
  ext i
  by_cases hi : i = s
  · subst i
    simp [disp,variableAt,pairMask,onePoint,hne]
  · simp [disp,variableAt,pairMask,onePoint,hi]

theorem second_coherent (ho : T.Oriented C b) (hl : Live B b)
    (hs : col b s ≠ 0) (hj : col b j ≠ 0)
    (h₁ : ¬Found T b C s t) (h₂ : ¬Exposes T b C j s t) :
    Coherent B (b.map (liftHom m K))
      (moveR (C.map (liftHom m K))
        (res (C.map (liftHom m K)) (displacement (pairMask s j) t)) (b.map (liftHom m K))) := by
  by_cases he : s = j
  · subst j
    have hh : pairMask s s = onePoint s := by ext i; simp [pairMask,onePoint]
    rw [hh]
    exact first_coherent ho hl hs h₁
  let f := liftHom m K
  let A := C.map f
  let Z := res A (displacement (pairMask s j) t)
  have hr : Resolves A (displacement (onePoint s) t) (atOne C t s) :=
    of_regular (displacement_regular _ _ _)
  have hz : Resolves A (displacement (onePoint s) t + dx t j • pin j) Z := by
    rw [← pair_dx t he]
    exact of_regular (displacement_regular _ _ _)
  have hw := of_regular (after_regular hr hz.regular)
  rw [advance_input hr hw hz]
  refine (first_coherent ho hl hs h₁).trans ?_
  have hj' := col_atOne hj C t s
  have hh : ¬ Escapes B (newB C b t s) (newC C t s) j :=
    fun e => h₂ (Or.inr (e.move (ho.atOne t s) (hl.atOne C t s) hj' 0))
  exact gate_coherent hh hj' hw

theorem mask_kill (hr : Resolves C X S) (hx : mask B K * X = 0) :
    mask B K * S = 0 := by
  have h := congrArg (mask B K * ·) hr.left
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hx,Matrix.zero_mul,
    Matrix.zero_mul,zero_add] at h
  exact h.symm

theorem coherent_kills (hr : Resolves C X S) (hx : mask B K * X = 0)
    (hp : π * mask B K = π) (hz : π*b = 0) (h : Coherent B b (moveR C S b)) :
    outsideRow π C B * S * b = 0 := by
  have he := coherent_zero hp hz h
  rw [moveR,Matrix.mul_add,hz,zero_add,← Matrix.mul_assoc,← Matrix.mul_assoc] at he
  rw [outsideRow,Matrix.mul_assoc _ (1 - mask B K),Matrix.sub_mul,Matrix.one_mul,
    mask_kill hr hx,sub_zero,he]

theorem remote_quiet (ho : T.Oriented C b) (hl : Live B b)
    (hs : col b s ≠ 0) (hj : col b j ≠ 0) (hs' : B s = false) (hj' : B j = false)
    (hp : π * mask B K = π) (hz : π*b = 0)
    (h₁ : ¬Found T b C s t) (h₂ : ¬Exposes T b C j s t) :
    Vanishes (outsideRow π C B) C b (pairMask s j) t := by
  let f := liftHom m K
  have hco := second_coherent ho hl hs hj h₁ h₂
  have he : mask B (FunctionField m K) * displacement (pairMask s j) t = 0 := by
    have hi : Inside (pairMask s j) (pairMask s j) := fun _ h => h
    have hu : Apart B (pairMask s j) := Apart.symm (by
      intro i h
      rcases pair_cases h with rfl | rfl <;> assumption)
    rw [← mask_displacement t hi,← Matrix.mul_assoc,mask_orth hu,Matrix.zero_mul]
  have hp' : π.map f * mask B (FunctionField m K) = π.map f := by
    rw [← mask_map B f,← Matrix.map_mul,hp]
  have hz' : π.map f * b.map f = 0 := by rw [← Matrix.map_mul,hz,Matrix.map_zero _ (map_zero _)]
  have he' : (outsideRow π C B).map f = outsideRow (π.map f) (C.map f) B := by
    rw [outsideRow,outsideRow,Matrix.map_mul,Matrix.map_mul,Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _),mask_map]
  unfold Vanishes
  rw [show liftHom m K = f from rfl,he']
  exact coherent_kills (of_regular (displacement_regular C _ _)) he hp' hz' hco

end Rank2.Forest
