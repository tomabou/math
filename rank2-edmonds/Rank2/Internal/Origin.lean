import Rank2.Internal.Displacement

/-! Specialization back to the regular center of a displacement, using
rational representations whose denominators specialize to one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil

variable {K : Type} [Field K] {m : ℕ} {s : Support m} {t : Fin m → K}

def At (t : Fin m → K) (x : FunctionField m K) (a : K) : Prop :=
  ∃ d p : Pol m K, MvPolynomial.eval t d = 1 ∧
    x * algebraMap (Pol m K) _ d = algebraMap (Pol m K) _ p ∧ MvPolynomial.eval t p = a

variable {x y : FunctionField m K} {a b : K}

namespace At

theorem const (t : Fin m → K) (a : K) : At t (liftHom m K a) a :=
  ⟨1, MvPolynomial.C a, map_one _, by simp [liftHom, FunctionField], by simp⟩

theorem zero (t : Fin m → K) : At t 0 0 := by simpa using const t 0
theorem one (t : Fin m → K) : At t 1 1 := by simpa using const t 1

theorem eq_zero (h : At t x a) (hx : x = 0) : a = 0 := by
  obtain ⟨d,p,_,he,rfl⟩ := h
  have hp : p = 0 := by
    apply IsFractionRing.injective (Pol m K) (FunctionField m K)
    rw [← he,hx,zero_mul,map_zero]
  rw [hp,map_zero]

theorem ne_zero (h : At t x a) (ha : a ≠ 0) : x ≠ 0 := fun hx => ha (h.eq_zero hx)

theorem add (h : At t x a) (k : At t y b) : At t (x+y) (a+b) := by
  obtain ⟨d,p,hd,he,rfl⟩ := h
  obtain ⟨e,q,hf,hg,rfl⟩ := k
  refine ⟨d*e,p*e+d*q,by simp [hd,hf],?_,by simp [hd,hf]⟩
  rw [map_mul,map_add,map_mul,map_mul,← he,← hg]
  ring

theorem neg (h : At t x a) : At t (-x) (-a) := by
  obtain ⟨d,p,hd,he,rfl⟩ := h
  exact ⟨d,-p,hd,by rw [neg_mul,he,map_neg],map_neg _ _⟩

theorem sub (h : At t x a) (k : At t y b) : At t (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : At t x a) (k : At t y b) : At t (x*y) (a*b) := by
  obtain ⟨d,p,hd,he,rfl⟩ := h
  obtain ⟨e,q,hf,hg,rfl⟩ := k
  refine ⟨d*e,p*q,by simp [hd,hf],?_,map_mul _ _ _⟩
  rw [map_mul,map_mul,← he,← hg]
  ring

theorem sum {I : Type} (u : Finset I) {x : I → FunctionField m K} {a : I → K}
    (h : ∀ i ∈ u, At t (x i) (a i)) : At t (∑ i ∈ u, x i) (∑ i ∈ u, a i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using zero t
  | insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end At

variable {I J U : Type}

def MatAt (t : Fin m → K) (A : Matrix I J (FunctionField m K)) (B : Matrix I J K) : Prop :=
  ∀ i j, At t (A i j) (B i j)

namespace MatAt
variable {A X : Matrix I J (FunctionField m K)} {B Y : Matrix I J K}

theorem const (t : Fin m → K) (A : Matrix I J K) :
    MatAt t (A.map (liftHom m K)) A := fun i j => At.const t (A i j)

theorem add (h : MatAt t A B) (k : MatAt t X Y) : MatAt t (A+X) (B+Y) :=
  fun i j => (h i j).add (k i j)

theorem mul [Fintype J] (h : MatAt t A B) {X : Matrix J U (FunctionField m K)}
    {Y : Matrix J U K} (k : MatAt t X Y) : MatAt t (A*X) (B*Y) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact At.sum _ (fun r _ => (h i r).mul (k r j))

theorem eq_zero (h : MatAt t A B) (he : A = 0) : B = 0 := by
  ext i j
  exact (h i j).eq_zero (by rw [he]; rfl)

theorem ne_zero (h : MatAt t A B) (hb : B ≠ 0) : A ≠ 0 :=
  fun he => hb (h.eq_zero he)

end MatAt

theorem res_origin (C : Mid m K) (s : Support m) (t : Fin m → K) :
    MatAt t (res (C.map (liftHom m K)) (displacement s t)) 0 := by
  let f := algebraMap (Pol m K) (FunctionField m K)
  let g := MvPolynomial.eval t
  let X := scale (variableAt s t)
  let D := 1-C.map MvPolynomial.C * X
  let B := 1-C.map (liftHom m K) * displacement s t
  have hX : X.map g = 0 := by
    rw [show X = scale (variableAt s t) from rfl, scale_map]
    ext i j
    by_cases e : i = j
    · subst j
      cases hs : s i.1 <;> simp [scale,variableAt,g,hs]
    · simp [scale,e]
  have hD : g.mapMatrix D = 1 := by
    simp only [D,map_sub,map_one,map_mul,RingHom.mapMatrix_apply,hX,Matrix.mul_zero,sub_zero]
  have hB : f.mapMatrix D = B := by
    rw [show D = 1-C.map MvPolynomial.C * X from rfl,map_sub,map_one,map_mul,
      RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,scale_variableAt]
    rfl
  have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp (displacement_regular C s t)
  intro i j
  refine ⟨D.det,(X * D.adjugate) i j,?_,?_,?_⟩
  · change g D.det = 1
    rw [RingHom.map_det,hD,Matrix.det_one]
  · have e : B.det • res (C.map (liftHom m K)) (displacement s t) =
        (X * D.adjugate).map f := by
      rw [res,Matrix.map_mul,scale_variableAt,← RingHom.mapMatrix_apply f,RingHom.map_adjugate,hB]
      have q : B.adjugate = B.det • B⁻¹ := by
        calc
          _ = B⁻¹ * (B*B.adjugate) := by
            rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
          _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
      rw [q,Matrix.mul_smul]
    change _ * f D.det = f _
    rw [RingHom.map_det,hB,mul_comm]
    exact congrFun (congrFun e i) j
  · change (X * D.adjugate).map g i j = _
    rw [Matrix.map_mul,hX,Matrix.zero_mul]

end Rank2.Internal
