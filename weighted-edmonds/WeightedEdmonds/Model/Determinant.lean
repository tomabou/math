import WeightedEdmonds.Model.FieldBounds
import WeightedEdmonds.Model.Matrix

noncomputable section
namespace Cost.Elim

open Matrix
abbrev Sq (m : ℕ) (k : Type) := Matrix (Fin m) (Fin m) k

variable {k : Type} [Field k] {m : ℕ}

open RCost.Expansion
variable {K : Type} [Field K] {H : K → ℕ} [Work H k]
    {A : Sq m k} {b : ℕ}

/-- The permutations enter only in the height proof. -/
def limit (m b : ℕ) :=
  let v := 2+(m*m)*b
  (2+m*v+2+m*m)+(2+m*v)

theorem det_limit (hb : ∀ i j, hgt H (A i j) ≤ b) :
    hgt H A.det ≤ limit m b := by
  obtain ⟨z,hz,hn,hs,hm⟩ :=
    hgt_clear H (fun u : Fin m × Fin m => A u.1 u.2) (fun u => hb u.1 u.2)
  simp only [Fintype.card_prod,Fintype.card_fin] at hs hm
  let v := 2+(m*m)*b
  have hu : Limited H (2+m*v+2+m*m) (z^m*A.det) := by
    rw [Matrix.det_apply']
    apply Limited.scaled_sum _ (perm_bound m)
    intro σ
    apply Limited.scaled_sign
    apply Limited.scaled_prod
    intro i
    exact ⟨(hm (σ i,i)).1,(hm (σ i,i)).2⟩
  have hv : Limited H v z := ⟨hz,hs⟩
  have hx := (hgt_div H _ _).trans (Nat.add_le_add hu.small (hv.power m).small)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hn)] at hx
  exact hx

theorem inv_entry (A : Sq m k) (i j : Fin m) :
    A⁻¹ i j = A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_apply,smul_eq_mul,adjugate_apply]

theorem inv_limit (hb : ∀ i j, hgt H (A i j) ≤ b) (h : 2 ≤ b) (i j : Fin m) :
    hgt H (A⁻¹ i j) ≤ limit m b + limit m b := by
  rw [inv_entry]
  apply (hgt_mul H ..).trans
  refine Nat.add_le_add ((hgt_inv H _).trans (det_limit hb)) (det_limit ?_)
  intro a c
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]; split
    · exact (hgt_one H k).trans h
    · exact (hgt_zero H k).trans h
  · exact hb a c

end Cost.Elim

end

noncomputable section
namespace Cost.Elim

open Matrix

variable {k : Type} [Field k] {m : ℕ}

variable {A R U : Sq m k} {v : Fin m → k} {i : Fin m}

def trial (A : Sq m k) (i j : Fin m) : Fin m → k :=
  fun b => if j = i then A b i else A b i + A b j

def amend (U : Sq m k) (i : Fin m) (v : Fin m → k) : Sq m k :=
  of fun a b => U a b - ((U *ᵥ v) a - (1 : Sq m k) a i) / (U *ᵥ v) i * U i b

theorem det_step (h : R.det ≠ 0) (v : Fin m → k) (i : Fin m) :
    (R.updateCol i v).det = R.det * (R⁻¹ *ᵥ v) i := by
  rw [← cramer_apply, ← det_smul_inv_mulVec_eq_cramer R v (isUnit_iff_ne_zero.mpr h)]
  rfl

theorem amend_mul (U G : Sq m k) (v : Fin m → k) (i a j : Fin m) :
    (amend U i v * G) a j = (U * G) a j -
      ((U *ᵥ v) a - (1 : Sq m k) a i) / (U *ᵥ v) i * (U * G) i j := by
  simp only [mul_apply,amend,of_apply,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem replace_apply (U R : Sq m k) (v : Fin m → k) (i a : Fin m) :
    (U * R.updateCol i v) a i = (U *ᵥ v) a := by
  simp only [mul_apply,updateCol_self,mulVec,dotProduct]

theorem retain_apply (U R : Sq m k) (v : Fin m → k) (i a j : Fin m) (hj : j ≠ i) :
    (U * R.updateCol i v) a j = (U * R) a j := by
  simp only [mul_apply,updateCol_ne hj]

theorem amend_eq (hr : U * R = 1) (h : (U *ᵥ v) i ≠ 0) :
    amend U i v = (R.updateCol i v)⁻¹ := by
  symm
  apply inv_eq_left_inv
  ext a j
  rw [amend_mul]
  by_cases hj : j = i
  · rw [hj,replace_apply,replace_apply,div_mul_cancel₀ _ h,sub_sub_cancel]
  · rw [retain_apply _ _ _ _ _ _ hj,retain_apply _ _ _ _ _ _ hj,hr,one_apply_ne (Ne.symm hj),
      mul_zero,sub_zero]

theorem trial_det (G : Sq m k) (i j : Fin m) :
    (G.updateCol i (trial G i j)).det = G.det := by
  by_cases h : j = i
  · have he : G.updateCol i (trial G i j) = G := by
      ext a b
      by_cases hb : b = i
      · simp [hb,h,trial]
      · rw [updateCol_ne hb]
    rw [he]
  · delta trial
    simpa only [h,if_false] using det_updateCol_add_self G (Ne.symm h)

end Cost.Elim

end

noncomputable section
namespace Cost.Elim

open Matrix

variable {k : Type} [Field k] {m : ℕ}

variable {A R U : Sq m k} {t : ℕ} {i j : Fin m}

/-- Fill a pivot prefix with the original, unprocessed columns. -/
def finish (A R : Sq m k) (t : ℕ) : Sq m k :=
  of fun a b => if b.val < t then R a b else A a b

structure Live (A : Sq m k) (t : ℕ) (R : Sq m k) : Prop where
  nz : R.det ≠ 0
  target : (finish A R t).det = A.det
  shape : ∀ a b, R a b = (1 : Sq m k) a b ∨ ∃ z, R a b = trial A b z a

theorem Live.initial (A : Sq m k) : Live A 0 1 := by
  refine ⟨by simp, ?_, fun _ _ => Or.inl rfl⟩
  have he : finish A 1 0 = A := by ext; simp [finish]
  rw [he]

theorem Live.end_det (h : Live A m R) : R.det = A.det := by
  have he : finish A R m = R := by ext a b; simp [finish]
  exact (congrArg Matrix.det he.symm).trans h.target

theorem finish_step (A R : Sq m k) (h : i.val ≤ j.val) :
    finish A (R.updateCol i (trial A i j)) (i.val+1) =
      (finish A R i.val).updateCol i (trial (finish A R i.val) i j) := by
  ext a b
  simp only [finish,of_apply,updateCol_apply,trial,show ¬j.val < i.val by omega,
    if_false,lt_self_iff_false]
  by_cases he : b = i
  · subst b; simp
  · simp only [he,if_false]
    have he' : b.val ≠ i.val := fun ha => he (Fin.ext ha)
    simp only [show b.val < i.val+1 ↔ b.val < i.val by omega]

def choice (A U : Sq m k) (i j : Fin m) :=
  i.val ≤ j.val ∧ (U *ᵥ trial A i j) i ≠ 0

theorem Live.advance (h : Live A i.val R) (hp : choice A R⁻¹ i j) :
    Live A (i.val+1) (R.updateCol i (trial A i j)) := by
  constructor
  · rw [det_step h.nz]
    exact mul_ne_zero h.nz hp.2
  · rw [finish_step A R hp.1,trial_det,h.target]
  · intro a b
    by_cases he : b = i
    · subst b; exact Or.inr ⟨j,updateCol_self⟩
    · rw [updateCol_ne he]; exact h.shape _ _

theorem Live.stuck (h : Live A i.val R) (hn : ¬ ∃ j, choice A R⁻¹ i j) : A.det = 0 := by
  have hz (j : Fin m) (hj : i.val ≤ j.val) : (R⁻¹ *ᵥ trial A i j) i = 0 := by
    by_contra ho
    exact hn ⟨j,hj,ho⟩
  have h0 : (R⁻¹ * A) i i = 0 := by
    simpa only [trial,if_true,mulVec,dotProduct,mul_apply] using hz i le_rfl
  have ht : (R⁻¹ * finish A R i.val).det = 0 := by
    apply det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hj : j.val < i.val
    · have he : (R⁻¹ * finish A R i.val) i j = (R⁻¹ * R) i j := by simp only [mul_apply,finish,of_apply,if_pos hj]
      rw [he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.nz),one_apply_ne (by omega)]
    · have he : (R⁻¹ * finish A R i.val) i j = (R⁻¹ * A) i j := by simp only [mul_apply,finish,of_apply,if_neg hj]
      rw [he]
      by_cases he : j = i
      · rwa [he]
      have hc : (R⁻¹ * A) i i + (R⁻¹ * A) i j = 0 := by
        simpa only [trial,he,if_false,mulVec,dotProduct,mul_apply,mul_add,Finset.sum_add_distrib]
          using hz j (by omega)
      rwa [h0,zero_add] at hc
  rw [det_mul,h.target,det_nonsing_inv,Ring.inverse_eq_inv] at ht
  exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero h.nz)

end Cost.Elim

end

noncomputable section
namespace Cost.Elim

open Matrix

variable {k : Type} [Field k] {m : ℕ}

variable {A R U : Sq m k} {t : ℕ} {i j : Fin m} {z : k}

def At (A : Sq m k) (t : ℕ) (z : k) (U : Sq m k) :=
  (z = 0 ∧ U = 0 ∧ A.det = 0) ∨ ∃ R, Live A t R ∧ z = R.det ∧ U = R⁻¹

theorem begin (A : Sq m k) : At A 0 1 1 :=
  Or.inr ⟨1,Live.initial _,det_one.symm,by simp⟩

theorem At.last (h : At A m z U) : z = A.det := by
  rcases h with ⟨rfl,_,h⟩|⟨R,h,rfl,_⟩
  · exact h.symm
  · exact h.end_det

theorem At.no_pivot (h : At A i.val z U) (hn : ¬ ∃ j, choice A U i j) :
    At A (i.val+1) 0 0 := by
  refine Or.inl ⟨rfl,rfl,?_⟩
  rcases h with ⟨_,_,h⟩|⟨R,h,_,rfl⟩
  · exact h
  · exact h.stuck hn

theorem At.pivot (h : At A i.val z U) (hp : choice A U i j) :
    At A (i.val+1) (z * (U *ᵥ trial A i j) i) (amend U i (trial A i j)) := by
  rcases h with ⟨_,rfl,_⟩|⟨R,h,rfl,rfl⟩
  · exact (hp.2 (by simp)).elim
  · exact Or.inr ⟨_,h.advance hp,(det_step h.nz _ _).symm,
      amend_eq (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.nz)) hp.2⟩

variable {K : Type} [Field K] {H : K → ℕ} [Work H k] {b : ℕ}

def pairCode (H : K → ℕ) [Work H k] (z : k) (U : Sq m k) : Val K :=
  .pair (enc H z) (.vec m fun i => .vec m fun j => enc H (U i j))

def valid (H : K → ℕ) [Work H k] (A : Sq m k) (t : ℕ) (v : Val K) :=
  ∃ z U, At A t z U ∧ v = pairCode H z U

def ceiling (m b : ℕ) :=
  let L := limit m (b+b+2)
  max 2 (L+L)

theorem At.bound (ha : ∀ i j, hgt H (A i j) ≤ b) (h : At A t z U) :
    hgt H z ≤ ceiling m b ∧ ∀ i j, hgt H (U i j) ≤ ceiling m b := by
  rcases h with ⟨rfl,rfl,_⟩|⟨R,h,rfl,rfl⟩
  · have hz := (hgt_zero H k).trans (le_max_left 2 (limit m (b+b+2) + limit m (b+b+2)))
    exact ⟨hz,fun _ _ => hz⟩
  have hr (i j) : hgt H (R i j) ≤ b+b+2 := by
    rcases h.shape i j with he|⟨l,he⟩
    · rw [he,one_apply]
      split
      · exact (hgt_one H k).trans (by omega)
      · exact (hgt_zero H k).trans (by omega)
    · rw [he,trial]
      split
      · exact (ha i j).trans (by omega)
      · exact (hgt_add H _ _).trans (by have := ha i j; have := ha i l; omega)
  exact ⟨(det_limit hr).trans ((Nat.le_add_right ..).trans (le_max_right ..)),
    fun i j => (inv_limit hr (by omega) i j).trans (le_max_right ..)⟩

theorem valid_bound (ha : ∀ i j, hgt H (A i j) ≤ b)
    {v : Val K} (h : valid H A t v) : v.height H ≤ max (nb m) (ceiling m b) := by
  obtain ⟨z,U,h,rfl⟩ := h
  obtain ⟨hz,hu⟩ := h.bound ha
  simp only [pairCode,Val.height]
  refine max_le ((height_enc H z).trans (hz.trans (le_max_right ..)))
    (max_le (le_max_left ..) (Finset.sup_le fun i _ => ?_))
  exact max_le (le_max_left ..) (Finset.sup_le fun j _ =>
    (height_enc H _).trans ((hu i j).trans (le_max_right ..)))

end Cost.Elim

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open Matrix
variable [Work S] {n : X → ℕ}

namespace Elim
export Cost.Elim (Sq At ceiling limit pairCode choice trial amend valid valid_bound)

omit [Work S] in
theorem limit_bits {B : X → ℕ} (hn : Bits E n) (hb : Bits E B) :
    Bits E (fun x => limit (n x) (B x)) := by
  have v := (Bits.const 2).add ((hn.mul hn).mul hb)
  have w := (Bits.const 2).add (hn.mul v)
  exact ((w.add (.const 2)).add (hn.mul hn)).add w

variable {A R : (x : X) → Sq (n x) (S.k (χ x))} {i j : (x : X) → Fin (n x)} {z : (x : X) → S.k (χ x)}
    {b t : X → ℕ}

theorem input_bound (hn : N E n) (ha : Mat E A) :
    ∃ b, Bits E b ∧ ∀ x i j, hgt (S.H (χ x)) (A x i j) ≤ b x := by
  let a (x : X) (p : Fin (n x * n x)) :=
    hgt (S.H (χ x)) (A x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  have h : ∃ b, Bits E b ∧ ∀ x i, a x i ≤ b x := by
    apply Bits.uniform (hn.mul hn).small
    intro Y σ D e p hp
    obtain ⟨hi,hj⟩ := (hn.comp e).decompose (i := p) hp
    exact (ha e _ _ hi hj).bits
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb,fun x i j => by simpa only [a,Equiv.symm_apply_apply] using he x (finProdFinEquiv (i,j))⟩

omit [Work S] in
theorem ceiling_bits (hn : N E n) (hb : Bits E b) :
    Bits E (fun x => ceiling (n x) (b x)) := by
  have h := limit_bits hn.small.bits ((hb.add hb).add (.const 2))
  exact (Bits.const 2).max (h.add h)

theorem build (hn : N E n) (hz : F E z) (hu : Mat E R) :
    P E (fun x => pairCode (S.H (χ x)) (z x) (R x)) := by
  apply hz.code.pair
  apply P.vec hn
  intro Y σ D e i hi
  apply P.vec (hn.comp e)
  intro Z τ U g j hj
  exact (hu (e.trans g) _ j (hi.comp g) hj).code

theorem read (hn : N E n) (hb : Bits E b) (ha : ∀ x i j, hgt (S.H (χ x)) (A x i j) ≤ b x)
    (hc : P E (fun x => pairCode (S.H (χ x)) (z x) (R x))) (ht : ∀ x, At (A x) (t x) (z x) (R x)) :
    F E z ∧ Mat E R := by
  have hm := ceiling_bits hn hb
  refine ⟨⟨hc.fst,hm.mono fun x => ((ht x).bound (ha x)).1⟩,?_⟩
  intro Y σ D e i j hi hj
  have hr : P E (fun x => .vec (n x) fun a => .vec (n x) fun b => enc (S.H (χ x)) (R x a b)) := hc.snd
  exact ⟨(hr.get_comp e i hi).get (i := j) hj,(hm.comp e).mono fun y =>
    ((ht (σ y)).bound (ha (σ y))).2 _ _⟩

theorem trial_cost (ha : Mat E A) (hi : N E (fun x => (i x).val))
    (hj : N E (fun x => (j x).val)) {a : (x : X) → Fin (n x)}
    (hr : N E (fun x => (a x).val)) :
    F E (fun x => trial (A x) (i x) (j x) (a x)) := by
  have h := ha (.refl E) a i hr hi
  simp only [trial,Fin.ext_iff]
  exact F.branch (hj.eq hi) h (h.add (ha (.refl E) a j hr hj))

theorem pivot_cost (hn : N E n) (ha : Mat E A) (hu : Mat E R)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val))
    {a : (x : X) → Fin (n x)} (hr : N E (fun x => (a x).val)) :
    F E (fun x => (R x *ᵥ trial (A x) (i x) (j x)) (a x)) := by
  simp only [mulVec,dotProduct]
  apply F.sum hn
  intro Y σ D e l hl
  exact (hu e _ l (hr.comp e) hl).mul (trial_cost (ha.comp e) (hi.comp e) (hj.comp e) hl)

theorem test_cost (hn : N E n) (ha : Mat E A) (hu : Mat E R)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    B E (fun x => choice (A x) (R x) (i x) (j x)) :=
  (hi.le hj).and ((pivot_cost hn ha hu hi hj hi).ne F.zero)

theorem amend_cost (hn : N E n) (ha : Mat E A) (hu : Mat E R)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    Mat E (fun x => amend (R x) (i x) (trial (A x) (i x) (j x))) := by
  intro Y σ D e a b hra hrb
  have h := pivot_cost (A := fun y => A (σ y)) (R := fun y => R (σ y))
    (i := fun y => i (σ y)) (j := fun y => j (σ y)) (a := a) (hn.comp e) (ha.comp e) (hu.comp e) (hi.comp e) (hj.comp e) hra
  have g := (pivot_cost hn ha hu hi hj hi).comp e
  have u := Mat.one (n := n) e a _ hra (hi.comp e)
  exact (hu e a b hra hrb).sub (((h.sub u).div g).mul (hu e _ b (hi.comp e) hrb))

end Elim
end UCost

end

/-!
# Polynomial-size determinant elimination

The maintained matrix starts at the identity. At each stage its next
column is replaced by the corresponding input column, possibly after
adding one as yet unprocessed column. This keeps the completed determinant
unchanged. A zero pivot with no successful trial certifies singularity.
The program stores the determinant and inverse. The matrix witnessing the
invariant is not needed in memory.
-/
noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open Matrix
variable [Work S] {n : X → ℕ}

namespace Elim
export Cost.Elim (begin inv_entry)
variable {A R : (x : X) → Sq (n x) (S.k (χ x))} {i j : (x : X) → Fin (n x)} {z : (x : X) → S.k (χ x)}
    {b t : X → ℕ}

theorem next (hn : N E n) (ha : Mat E A) (hu : Mat E R) (hz : F E z)
    (hi : N E (fun x => (i x).val))
    (ht : ∀ x, At (A x) (i x).val (z x) (R x)) :
    HasRun E (fun x => valid (S.H (χ x)) (A x) ((i x).val+1)) := by
  let pred := fun (x : X) j => choice (A x) (R x) (i x) j
  have hp : B E (fun x => ∃ j, pred x j) := by
    apply B.ex hn
    intro Y σ D e j hj
    exact test_cost (A := fun y => A (σ y)) (R := fun y => R (σ y))
      (i := fun y => i (σ y)) (j := j) (hn.comp e) (ha.comp e) (hu.comp e) (hi.comp e) hj
  apply HasRun.split hp
  · intro Y σ D e h
    obtain ⟨j,hj,he⟩ := N.select (hn.comp e) (p := fun y => pred (σ y)) (by
      intro Z τ U g j hj
      let d := e.trans g
      exact test_cost (A := fun z => A (σ (τ z))) (R := fun z => R (σ (τ z)))
        (i := fun z => i (σ (τ z))) (j := j) (hn.comp d) (ha.comp d) (hu.comp d)
        (hi.comp d) hj) h
    have hq := pivot_cost (A := fun y => A (σ y)) (R := fun y => R (σ y))
      (i := fun y => i (σ y)) (j := j) (a := fun y => i (σ y)) (hn.comp e) (ha.comp e)
      (hu.comp e) (hi.comp e) hj (hi.comp e)
    let J := fun y => amend (R (σ y)) (i (σ y)) (trial (A (σ y)) (i (σ y)) (j y))
    have hr : Mat D J := amend_cost (A := fun y => A (σ y)) (R := fun y => R (σ y))
      (i := fun y => i (σ y)) (j := j) (hn.comp e) (ha.comp e)
      (hu.comp e) (hi.comp e) hj
    refine ⟨_,build (R := J) (hn.comp e) ((hz.comp e).mul hq) hr,fun y => ?_⟩
    exact ⟨_,_,(ht (σ y)).pivot (he y),rfl⟩
  · intro Y σ D e h
    refine ⟨_,build (R := fun _ => 0) (hn.comp e) F.zero
      (Mat.zero (n := fun y => n (σ y)) (E := D)),fun y => ?_⟩
    exact ⟨_,_,(ht (σ y)).no_pivot (h y),rfl⟩

theorem run (hn : N E n) (ha : Mat E A) :
    HasRun E (fun x => valid (S.H (χ x)) (A x) (n x)) := by
  obtain ⟨b,hb,hA⟩ := input_bound hn ha
  apply P.iterate hn (fun x => valid (S.H (χ x)) (A x))
  · refine ⟨_,build (R := fun _ => 1) hn F.one Mat.one,?_⟩
    exact fun x => ⟨_,_,begin (A x),rfl⟩
  · exact ⟨_,hn.small.nb.bits.max (ceiling_bits hn hb),fun x _ _ _ h => valid_bound (hA x) h⟩
  · intro Y σ D e t ht hlt v hv h
    unfold valid at h
    choose z R hp he using h
    obtain ⟨hz,hu⟩ := read (hn.comp e) (hb.comp e) (fun y => hA (σ y)) (hv.congr he) hp
    exact next (A := fun y => A (σ y)) (R := R) (i := fun y => ⟨t y,hlt y⟩)
      (hn.comp e) (ha.comp e) hu hz ht hp

end Elim

namespace Mat

variable {A : (x : X) → Elim.Sq (n x) (S.k (χ x))}

theorem det (h : Mat E A) (hn : N E n) : F E (fun x => (A x).det) := by
  obtain ⟨v,hv,hg⟩ := Elim.run hn h
  unfold Elim.valid at hg
  choose z R hp he using hg
  obtain ⟨b,hb,ha⟩ := Elim.input_bound hn h
  exact (Elim.read hn hb ha (hv.congr he) hp).1.congr (fun x => (hp x).last)

/-- Compute entries by determinants, including the singular case. -/
theorem inv (h : Mat E A) (hn : N E n) : Mat E (fun x => (A x)⁻¹) := by
  intro Y σ D e i j hi hj
  let G := fun y => (A (σ y)).updateRow (j y) (Pi.single (i y) 1)
  have hg : Mat D G := by
    intro Z τ U g a b ha hb
    simp only [G,updateRow_apply,Pi.single_apply,Fin.ext_iff]
    refine F.branch (ha.eq (hj.comp g)) ?_ (h (e.trans g) a b ha hb)
    exact F.branch (hb.eq (hi.comp g)) F.one F.zero
  exact (((h.det hn).comp e).inv.mul (hg.det (hn.comp e))).congr
    fun _ => (Elim.inv_entry ..).symm

end Mat
end UCost

end
