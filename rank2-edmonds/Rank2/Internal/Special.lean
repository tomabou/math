import Rank2.Internal.PlainMap

/-! A zero in the generic centered data persists at every allowed
specialization, even over an extension field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Pencil Transfer
open Rank2.Prime (H gap clean Edge)
open scoped Matrix
variable {m : ℕ} {K L : Type} [Field K] [Field L]
  {a : Left m K} {b : Right m K} {C : Mid m K}
  {s : Support m} {i j : Fin m} {u v : Ix}
  {g : Pol m K →+* L} {f : K →+* L} {x : Fin m → L} {S : Mid m L}

def base (C : Mid m K) (s : Support m) :=
  res (C.map (liftHom m K)) (scales (disp s 0))
def left (a : Left m K) (C : Mid m K) (s : Support m) :=
  moveL (C.map (liftHom m K)) (base C s) (a.map (liftHom m K))
def right (C : Mid m K) (b : Right m K) (s : Support m) :=
  moveR (C.map (liftHom m K)) (base C s) (b.map (liftHom m K))
def mid (C : Mid m K) (s : Support m) :=
  advance (C.map (liftHom m K)) (base C s)
def top (a : Left m K) (C : Mid m K) (b : Right m K) (s : Support m) :=
  clean (Rect.normal (left a C s) (mid C s) (right C b s))

theorem regular_base (C : Mid m K) (s : Support m) :
    Resolves (C.map (liftHom m K)) (scales (disp s 0)) (base C s) :=
  of_regular (disp_regular C s 0)

theorem global (x : Fin m → L) : Supported (Support.all m) x := fun _ he => by cases he

theorem silent_base (h : Vanishes a C b (Support.all m) 0) (s : Support m) :
    Vanishes (left a C s) (mid C s) (right C b s) (Support.all m) 0 :=
  h.extend_shift le_rfl _ (global _) (regular_base C s) 0

theorem specialize (C : Mid m K) (s : Support m) (n : ℕ)
    {p : Pol m K} {y : L} (hx : Supported s x)
    (hr : Resolves (C.map f) (scales x) S)
    (hz : algebraMap (Pol m K) (FunctionField m K) p = 0)
    (he : ∀ g : Pol m K →+* L, g.comp MvPolynomial.C = f →
      (scale (variableAt s (0 : Fin m → K))).map g = scales x →
      g p = g (den C s 0)^n * y) : y = 0 := by
  let g : Pol m K →+* L := MvPolynomial.eval₂Hom f x
  have hf : g.comp MvPolynomial.C = f := by ext a; simp [g]
  have hX : (scale (variableAt s (0 : Fin m → K))).map g = scales x := by
    rw [scale_map,scale_field]
    congr 1
    funext u
    unfold Supported at hx
    cases hu : s u <;> simp [variableAt,g,hu,hx]
  have hd : g (den C s 0) ≠ 0 := by
    rw [den_map C hf hX,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
    exact hr.regular
  have ep : p = 0 := IsFractionRing.injective (Pol m K) (FunctionField m K)
    (hz.trans (map_zero _).symm)
  have eh := he g hf hX
  rw [ep,map_zero] at eh
  exact (mul_eq_zero.mp eh.symm).resolve_left (pow_ne_zero n hd)

theorem generic_scale (s : Support m) :
    (scale (variableAt s (0 : Fin m → K))).map
      (algebraMap (Pol m K) (FunctionField m K)) = scales (disp s 0) :=
  (scale_variableAt s _).trans (scales_disp s _).symm

theorem signal_special (hx : Supported s x) (hr : Resolves (C.map f) (scales x) S)
    (hz : hit (left a C s) (mid C s) (right C b s) i j = 0) :
    hit (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
        (moveR (C.map f) S (b.map f)) i j = 0 := by
  refine specialize C s 3 (p := signal (lPoly a C s 0) (cPoly C s 0) (rPoly C b s 0) i j)
    hx hr ?_ ?_
  · have hr' := regular_base C s
    have he := generic_scale (K := K) s
    rw [signal_map,lPoly_map rfl he hr',cPoly_map rfl he hr',rPoly_map rfl he hr',
      signal_smul,signal_hit]
    exact mul_eq_zero_of_right _ hz
  · intro g hf hX
    rw [signal_map,lPoly_map hf hX hr,cPoly_map hf hX hr,rPoly_map hf hX hr,
      signal_smul,signal_hit]

theorem mark_special (hx : Supported s x) (hr : Resolves (C.map f) (scales x) S)
    (hz : mark (left a C s) (mid C s) (right C b s) i j u v = 0) :
    mark (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
        (moveR (C.map f) S (b.map f)) i j u v = 0 := by
  refine specialize C s 5 (p := mark (lPoly a C s 0) (cPoly C s 0) (rPoly C b s 0) i j u v)
    hx hr ?_ ?_
  · have hr' := regular_base C s
    have he := generic_scale (K := K) s
    rw [mark_map,lPoly_map rfl he hr',cPoly_map rfl he hr',rPoly_map rfl he hr',mark_smul]
    exact mul_eq_zero_of_right _ hz
  · intro g hf hX
    rw [mark_map,lPoly_map hf hX hr,cPoly_map hf hX hr,rPoly_map hf hX hr,mark_smul]

theorem tag_apply (f : K →+* L) (p q) :
    f (tag a b i p q) = tag (a.map f) (b.map f) i p q := by
  rw [←tag_map]; rfl

theorem tag_apply' {R : Type} [CommRing R] {A : Left m R} {B : Right m R}
    (f : R →+* L) (p q) :
    f (tag A B i p q) = tag (A.map f) (B.map f) i p q := by
  rw [←tag_map]; rfl

theorem tag_special (hx : Supported s x) (hr : Resolves (C.map f) (scales x) S)
    {p q : Fin 2}
    (hz : tag (left a C s) (right C b s) i p q = 0) :
    tag (moveL (C.map f) S (a.map f)) (moveR (C.map f) S (b.map f)) i p q = 0 := by
  refine specialize C s 2 (p := tag (lPoly a C s 0) (rPoly C b s 0) i p q)
    hx hr ?_ ?_
  · have hr' := regular_base C s
    have he := generic_scale (K := K) s
    rw [tag_apply',lPoly_map rfl he hr',rPoly_map rfl he hr',
      tag_smul,Matrix.smul_apply,smul_eq_mul]
    exact mul_eq_zero_of_right _ hz
  · intro g hf hX
    rw [tag_apply',lPoly_map hf hX hr,rPoly_map hf hX hr,
      tag_smul,Matrix.smul_apply,smul_eq_mul]

end Rank2.Internal.Plain
