import Rank2.Forest.Projection
import Rank2.Forest.Oriented

/-! Canonical candidates and the rank-one test.
A row is normalized by storing its inverse pivot in the supporting unit
column. This keeps each column of the right projection sparse. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Matrix Transfer Pencil

variable {m : ℕ} {K J I : Type} [Field K] {B : Support m}
    {C : Mid m K} {a : Left m K} {b : Right m K} {p q : Line m}
    {R : Matrix (Line m) J K}

def actual (R : Matrix (Line m) J K) (c : J) : Right m K :=
  R.submatrix id (fun _ => c)

omit [Field K] in
@[simp] theorem actual_apply (R : Matrix (Line m) J K) (c : J) (i : Line m) :
    actual R c i () = R i c := rfl

theorem mul_unit (M : Matrix I Unit K) (N : Matrix Unit J K) (i j) :
    (M * N) i j = M i () * N () j := by simp [Matrix.mul_apply]

def spike (q : Line m) (x : K) : Right m K :=
  Matrix.of fun i _ => if i = q then x else 0

def covSpike (q : Line m) (x : K) : Left m K :=
  Matrix.of fun _ j => if j = q then x else 0

theorem mul_spike (M : Matrix I (Line m) K) (q : Line m) (x : K) (i : I) :
    (M * spike q x) i () = M i q * x := by
  simp [Matrix.mul_apply,spike,mul_ite]

theorem covSpike_mul (M : Matrix (Line m) J K) (q : Line m) (x : K) (i : J) :
    (covSpike q x * M) () i = x * M q i := by
  simp [Matrix.mul_apply,covSpike,ite_mul]

theorem mask_spike (h : B q.1 = true) (x : K) : mask B K * spike q x = spike q x := by
  ext i j
  rw [mask_mul]
  by_cases hi : i = q
  · simp [hi,h]
  · simp [spike,hi]

theorem covSpike_mask (h : B q.1 = true) (x : K) :
    covSpike q x * mask B K = covSpike q x := by
  ext i j
  rw [mul_mask]
  by_cases hj : j = q
  · simp [hj,h]
  · simp [covSpike,hj]

def canonical (B : Support m) (a : Left m K) (b : Right m K) (p q : Line m) :
    Candidate m K :=
  ⟨B,a,mask B K * b,spike p (a () p)⁻¹,covSpike q (b q ())⁻¹⟩

theorem canonical_normal (ha : a * mask B K = a)
    (hp : B p.1 = true) (hq : B q.1 = true) (hx : a () p ≠ 0) (hy : b q () ≠ 0) :
    (canonical B a b p q).Normal := by
  refine ⟨⟨ha,?_,mask_spike hp _,covSpike_mask hq _⟩,?_,?_⟩
  · simp only [canonical,← Matrix.mul_assoc,mask_idem]
  · ext ⟨⟩ ⟨⟩
    simp [canonical,mul_spike,hx]
  · ext ⟨⟩ ⟨⟩
    simp [canonical,covSpike_mul,hq,hy]

theorem canonical_zero {t : Fin m → K} (h : Vanishes a C b B t) :
    Vanishes (canonical B a b p q).a C (canonical B a b p q).b B t := by
  let f := liftHom m K
  let E := mask B (FunctionField m K)
  have he : E * displacement B t = displacement B t :=
    mask_displacement _ (fun _ h => h)
  have hr := of_regular (displacement_regular C B t)
  have hw : res (C.map f) (displacement B t) * E = res (C.map f) (displacement B t) :=
    slice_retains (by rw [he]; exact hr) (mask_idem B) (mask_comm B B t)
  change a.map f * res (C.map f) (displacement B t) * (mask B K * b).map f = 0
  rw [Matrix.map_mul,mask_map,← Matrix.mul_assoc,Matrix.mul_assoc (a.map f),hw]
  exact h

theorem OnLine.factor (h : OnLine B b (actual R)) (hq : B q.1 = true)
    (hy : b q () ≠ 0) :
    mask B K * R = (canonical B a b p q).input * R := by
  rw [Candidate.input,Matrix.mul_assoc]
  ext ⟨i,j⟩ c
  simp only [canonical,mask_mul,mul_unit,covSpike_mul]
  by_cases hi : B i = true
  · obtain ⟨x,hx⟩ := h c
    have he (v : Line m) (hv : B v.1 = true) : R v c = x * b v () :=
      congrArg (fun z : Vec K => z v.2 ()) (hx v.1 hv)
    simp only [hi,↓reduceIte,he (i,j) hi,he q hq]
    rw [mul_comm x (b q ()),← mul_assoc (b q ())⁻¹,inv_mul_cancel₀ hy,one_mul,mul_comm]
  · simp [hi]

theorem canonical_factor_iff (hq : B q.1 = true) (hy : b q () ≠ 0) :
    mask B K * R = (canonical B a b p q).input * R ↔ OnLine B b (actual R) := by
  refine ⟨?_,fun h => h.factor hq hy⟩
  intro h c
  refine ⟨(b q ())⁻¹ * R q c,?_⟩
  intro i hi
  ext j ⟨⟩
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Candidate.input,Matrix.mul_assoc] at h
  have he := congrArg (fun M => M (i,j) c) h
  simpa [canonical,mul_unit,covSpike_mul,hi] using he

theorem canonical_out_apply (i j : Line m) :
    (canonical B a b p q).output i j = if i = p then (a () p)⁻¹ * a () j else 0 := by
  simp [Candidate.output,canonical,spike,mul_unit,ite_mul]

end Rank2.Forest
