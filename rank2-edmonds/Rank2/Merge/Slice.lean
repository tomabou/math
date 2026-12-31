import Rank2.Merge.Translate
import Rank2.Internal.Embed

/-! Restriction to a subfamily of variables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open scoped Matrix
variable {f : Fin k → Fin s} {w' : Fin k → K}

def liftIndex (f : Fin k → Fin s) (j : Block k c) : Block s c := (f j.1,j.2)
def E (c : ℕ) (f : Fin k → Fin s) : Matrix (Block s c) (Block k c) K :=
  (1 : Matrix (Block s c) (Block s c) K).submatrix id (liftIndex f)

def slice (f : Fin k → Fin s) (a : Chart s c u r K) : Chart k c u r K :=
  ((a.1.1 ∘ f,(Matrix.of a.1.2).submatrix (liftIndex f) (liftIndex f)),
    a.2.1,(Matrix.of a.2.2.1).submatrix id (liftIndex f),
    (Matrix.of a.2.2.2).submatrix (liftIndex f) id)

def Insert (f : Fin k → Fin s) (x : Fin s → K) (v : Fin k → K) (y : Fin s → K) :=
  (∀ j, y (f j) = v j) ∧ (∀ i, i ∉ Set.range f → y i = x i)

theorem mul_E {I : Type} (f : Fin k → Fin s) (A : Matrix I (Block s c) K) :
    A * E c f = A.submatrix id (liftIndex f) := by
  ext i j
  simp [Matrix.mul_apply,E,Matrix.one_apply,mul_ite]

theorem E_mul {I : Type} (f : Fin k → Fin s) (A : Matrix (Block s c) I K) :
    (E c f)ᵀ * A = A.submatrix (liftIndex f) id := by
  ext i j
  simp [Matrix.mul_apply,E,Matrix.one_apply,ite_mul]

theorem E_cov (f : Fin k → Fin s) (A : Matrix (Block s c) (Block s c) K) :
    (E c f)ᵀ * A * E c f = A.submatrix (liftIndex f) (liftIndex f) := by
  rw [E_mul,mul_E]; rfl

omit [Field K] in
theorem Insert.on (hi : Insert f x w' y) (hw : Allowed z (x ∘ f) w') : Allowed z x y := by
  intro i
  by_cases hm : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hm
    rw [hi.1]; exact hw j
  · exact Or.inl (hi.2 i hm)

theorem lift_inj (hf : Function.Injective f) :
    Function.Injective (liftIndex (c:=c) f) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ e
  simp only [liftIndex,Prod.mk.injEq] at e
  exact Prod.ext (hf e.1) e.2

theorem Insert.delta (hf : Function.Injective f) (hi : Insert f x w' y) :
    Merge.delta c x y = E c f * Merge.delta c (x ∘ f) w' * (E c f)ᵀ := by
  ext i j
  rw [Matrix.mul_apply,Merge.delta,diagonal_apply]
  simp only [Merge.delta,Matrix.mul_diagonal,Matrix.transpose_apply,E,
    Matrix.submatrix_apply,id_eq,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,
    mul_one,mul_zero]
  by_cases hm : i.1 ∈ Set.range f
  · obtain ⟨l,hl⟩ := hm
    let p : Block k c := (l,i.2)
    have he : liftIndex f p = i := Prod.ext hl rfl
    rw [Finset.sum_eq_single p]
    · rw [he]
      simp [p,hi.1,← hl,eq_comm]
    · intro l _ hn
      have h₀ : i ≠ liftIndex f l := fun h => hn (lift_inj hf (h.symm.trans he.symm))
      simp [h₀]
    · simp
  · have he (l : Block k c) : i ≠ liftIndex f l := fun h =>
      hm ⟨l.1,congrArg Prod.fst h.symm⟩
    simp [he,hi.2 _ hm]


theorem Insert.transfer (hf : Function.Injective f) (hi : Insert f a.1.1 w' y)
    (hl : Legal (slice f a).1 w') :
    Legal a.1 y ∧ slice f (recenter a y) = recenter (slice f a) w' := by
  let C := Matrix.of a.1.2
  let D := (E c f)ᵀ * C * E c f
  let X := Merge.delta c (a.1.1 ∘ f) w'
  let W := res D X
  let S := res C (Merge.delta c a.1.1 y)
  have hs : regular D X := by unfold D; rw [E_cov]; exact hl
  have h := restrict_res (E c f) (B:=C) (of_regular hs)
  rw [← hi.delta hf] at h
  have he : S = E c f * W * (E c f)ᵀ := h.res_eq
  let L := Matrix.of a.2.2.1
  let R := Matrix.of a.2.2.2
  have hd : D = (Matrix.of (slice f a).1.2) := E_cov _ _
  have hw : W = res (Matrix.of (slice f a).1.2) X := by rw [← hd]
  have hl' : L * E c f = Matrix.of (slice f a).2.2.1 := mul_E _ _
  have hr' : (E c f)ᵀ * R = Matrix.of (slice f a).2.2.2 := E_mul _ _
  refine ⟨h.regular,Prod.ext (Prod.ext (funext hi.1) ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · change (advance C S).submatrix (liftIndex f) (liftIndex f) =
      advance (Matrix.of (slice f a).1.2) (res (Matrix.of (slice f a).1.2) X)
    rw [← E_cov,← hw,← hd,he]
    simp only [D,advance,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  · funext j
    change a.2.1 j + (L*S*R) j j =
      a.2.1 j + (Matrix.of (slice f a).2.2.1 * res (Matrix.of (slice f a).1.2) X *
        Matrix.of (slice f a).2.2.2) j j
    rw [← hl',← hr',← hw,he]
    simp only [Matrix.mul_assoc]
  · change (moveL C S L).submatrix id (liftIndex f) =
      moveL (Matrix.of (slice f a).1.2) (res (Matrix.of (slice f a).1.2) X)
        (Matrix.of (slice f a).2.2.1)
    rw [← mul_E,← hl',← hw,← hd,he]
    simp only [D,moveL,Matrix.add_mul,Matrix.mul_assoc]
  · change (moveR C S R).submatrix (liftIndex f) id =
      moveR (Matrix.of (slice f a).1.2) (res (Matrix.of (slice f a).1.2) X)
        (Matrix.of (slice f a).2.2.2)
    rw [← E_mul,← hr',← hw,← hd,he]
    simp only [D,moveR,Matrix.mul_add,Matrix.mul_assoc]

theorem Insert.holds (hf : Function.Injective f) (hi : Insert f a.1.1 w' y)
    (hl : Holds (slice f a) w') : Holds a y := by
  obtain ⟨hr,he⟩ := hi.transfer hf hl.1
  refine ⟨hr,?_⟩
  change Nonzero (slice f (recenter a y)).2.1
  rw [he]
  exact hl.2

theorem slice_low (ha : Low g h (Chart s c u r) a) (f : Fin k → Fin s) :
    Low g h (Chart k c u r) (slice f a) :=
  ⟨⟨fun _ => ha.1.1 _,fun _ _ => ha.1.2 _ _⟩,ha.2.1,
    fun _ _ => ha.2.2.1 _ _,fun _ _ => ha.2.2.2 _ _⟩

theorem Ready.slice (ha : Ready g h z a) (hf : Function.Injective f) :
    Ready g h z (Merge.slice f a) := by
  classical
  refine ⟨ha.1,fun v hv hl => ?_⟩
  let y := fun i => if hm : i ∈ Set.range f then v hm.choose else a.1.1 i
  have hi : Insert f a.1.1 v y := by
    refine ⟨fun j => ?_,fun i hi => by rw [show y i = _ from dite_eq_right hi]⟩
    have hm : f j ∈ Set.range f := ⟨j,rfl⟩
    simp only [y,hm,↓reduceDIte,hf hm.choose_spec]
  obtain ⟨hr,he⟩ := hi.transfer hf hl
  rw [← he]
  exact slice_low (ha.2 _ (hi.on hv) hr) _

end Rank2.Merge
