import WeightedEdmonds.Scaling.Parameters
import WeightedEdmonds.Tables.Nodes

/-!
# Extending a comparison of noisy polynomial norms

An ordered embedding preserves both inequalities of a chart equality.
For each finite test support the controlling coefficient matrix has
independent rows. Express the other coefficient matrix in the integral
span of columns of a maximal minor, and map these identities.
-/
noncomputable section
namespace Fast.Transfer
open Matrix MvPolynomial WeightedCube.Minor Weighted.Gauss WScaling.Change
open scoped Classical

variable {K L Γ Δ J U V I A B : Type} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    {u : Valuation K Γ} {v : Valuation L Δ} {φ : K →+* L}

def Contract (u : Valuation K Γ) (v : Valuation L Δ) (φ : K →+* L) : Prop :=
  ∀ a, u a ≤ 1 → v (φ a) ≤ 1

theorem extend [Fintype J] [DecidableEq J] [Fintype A]
    (hφ : Contract u v φ) {M : Matrix J A K} {N : Matrix J B K}
    (hi : LinearIndependent K M.row) (h : Dominates u M N) :
    Dominates v (M.map φ) (N.map φ) := by
  obtain ⟨p,hp⟩ := exists_optimal (order u) M hi
  obtain ⟨_,E,hb,he⟩ := normalize_both u M N hi h hp
  have hx : cols M p * E.map u.integer.subtype = N := by
    rw [he,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.1),
      Matrix.one_mul]
  have hy : (cols M p).map φ * (E.map u.integer.subtype).map φ = N.map φ := by
    rw [← Matrix.map_mul, hx]
  intro a z ha i
  rw [← hy,← vecMul_vecMul]
  change v (∑ j, (a ᵥ* (cols M p).map φ) j * φ (u.integer.subtype (E j i))) ≤ v z
  apply (Gauge.ofVal v).sum_le
  intro j _
  rw [Gauge.ofVal_apply,v.map_mul]
  rw [mul_comm]
  exact mul_le_of_le_one_of_le (hφ _ (E j i).property) (ha (p j))

theorem value_map (φ : K →+* L) (S : Set (I →₀ ℕ)) (η : I → MvPolynomial U K) (i : S) :
    values (std L S) (MvPolynomial.map φ ∘ η) i =
      MvPolynomial.map φ (values (std K S) η i) := by
  change aeval _ (std L S i).val = MvPolynomial.map φ (aeval η (std K S i).val)
  rw [std_apply,std_apply,aeval_monomial,aeval_monomial]
  simp [Finsupp.prod]

theorem active_map (φ : K →+* L) (S : Set (I →₀ ℕ)) [Fintype S] (η : I → MvPolynomial U K) :
    active (std L S) (MvPolynomial.map φ ∘ η) = active (std K S) η := by
  simp only [active,value_map,support_map_of_injective _ φ.injective]

theorem std_map (φ : K →+* L) (S : Set (I →₀ ℕ)) [Fintype S] (η : I → MvPolynomial U K)
    (A : Finset (U →₀ ℕ)) :
    mat (values (std L S) (MvPolynomial.map φ ∘ η)) A =
      (mat (values (std K S) η) A).map φ := by
  ext i j
  simp only [mat,of_apply,value_map,coeff_map,Matrix.map_apply]

theorem linear_map_dom (φ : K →+* L) (S : Set (I →₀ ℕ)) [Fintype S]
    (η : I → MvPolynomial U K) (ζ : I → MvPolynomial V K)
    (A : Finset (U →₀ ℕ)) (B : Finset (V →₀ ℕ))
    (ha : A = active (std K S) η) (hb : B = active (std K S) ζ)
    (h : Dominates v ((matrix (std K S) η).map φ) ((matrix (std K S) ζ).map φ)) :
    Dominates v (mat (values (std L S) (MvPolynomial.map φ ∘ η)) A)
      (mat (values (std L S) (MvPolynomial.map φ ∘ ζ)) B) := by
  subst A B
  rw [std_map,std_map]
  exact h

theorem norm_le (hφ : Contract u v φ) {η : I → MvPolynomial U K} {ζ : I → MvPolynomial V K}
    (hi : AlgebraicIndependent K η)
    (h : ∀ f : MvPolynomial I K, norm u (aeval ζ f) ≤ norm u (aeval η f))
    (f : MvPolynomial I L) :
    norm v (aeval (MvPolynomial.map φ ∘ ζ) f) ≤ norm v (aeval (MvPolynomial.map φ ∘ η) f) := by
  let S : Set (I →₀ ℕ) := ↑f.support
  letI : Fintype S := FinsetCoe.fintype f.support
  have hdom := (dominates_iff u (std K S) η ζ).mpr (fun f _ => h f)
  have hd := extend hφ (matrix_indep _ _ hi) hdom
  have he : Dominates v (matrix (std L S) (MvPolynomial.map φ ∘ η))
      (matrix (std L S) (MvPolynomial.map φ ∘ ζ)) := by
    exact linear_map_dom φ S η ζ _ _ (active_map φ S η) (active_map φ S ζ) hd
  apply (dominates_iff v (std L S) _ _).mp he f
  exact Finsupp.mem_supported_support (R := L) (M := L) (α := I →₀ ℕ) f

end Fast.Transfer

end

noncomputable section
namespace Fast
open Cost
variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

abbrev Row (n : ℕ) (k : Type) := Fin n → k

end Fast

end

/-!
For the arithmetic program we keep every rational sample with bounded
numerator. Denominators can be clipped to the numerator. Thus no clock,
degree or array length in this schedule is exponential in the bit count.
-/

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

variable {k ι : Type} [Field k] [Fintype ι] {n a d M q j : ℕ}
    {g : Poly n k} {p : Weight n} {s : State n k} {θ : Fin n → k}
    {f : ι → WSlope.Test (Local a d) k}

def regular (f : ι → WSlope.Test (Local a d) k) (g : Poly n k) (p : Weight n)
    (s : State n k) (θ : Fin n → k) (q j : ℕ) : Prop :=
  Certified (canonical j f)
    (stateAt g (weights q p) (stretch q g p s) j d θ)

def Reserve (f : ι → WSlope.Test (Local a d) k) (g : Poly n k) (p : Weight n)
    (s : State n k) (θ : Fin n → k) (M : ℕ) : Prop :=
  ∀ q, 0 < q → ∀ j, 0 < j → j ≤ M → j ≤ q*s.prec.toNat → regular f g p s θ q j

theorem Reserve.twice (h : Reserve f g p s θ M) :
    Reserve f g (afterOp p .twice) (double s) θ M := by
  intro q hq j hj hM hs
  have he : (double s).prec.toNat = 2*s.prec.toNat := by change (2*s.prec).toNat = _; omega
  rw [he,← Nat.mul_assoc] at hs
  have hw : weights (q*2) p = weights q (afterOp p .twice) := by
    funext i
    simp [weights,afterOp,mul_assoc]
  have hu : ((q*2 : ℕ) : ℤ) * s.mu = (q:ℤ)*(double s).mu := by
    simp [double,mul_assoc]
  have hc := h (q*2) (by omega) j hj hM hs
  simp only [regular,stateAt,stretch,hw,hu] at hc ⊢
  exact hc

theorem Reserve.endpoint (h : Reserve f g p s θ M)
    (hp : 0 < s.prec.toNat) (hM : s.prec.toNat ≤ M) :
    Certified (canonical s.prec.toNat f) (stateAt g p s s.prec.toNat d θ) := by
  have hc := h 1 (by decide) _ hp hM (by simp)
  have hw : weights 1 p = p := by funext i; simp [weights]
  simpa only [regular,stateAt,stretch,hw,Nat.cast_one,one_mul] using hc

theorem Reserve.start (h : Certified (canonical 1 f)
    (coefficients d θ (current g (fun _ => 0) 0 1))) (he : s.mu = 0) :
    Reserve f g (fun _ => 0) s θ M := by
  intro q _ j hj _ _
  simp only [regular,stateAt,stretch,he,mul_zero]
  exact ((WSlope.Param.constant_stretch g _).table d θ).certified hj h

theorem low (g : Poly n k) (p : Weight n) (μ : ℤ) (hq : 0 < q) (he : j ≤ q) :
    current g (weights q p) ((q:ℤ)*μ) j =
      fun i => if i.val = 0 then WScaling.Polynomial.normalized p μ g 0 else 0 := by
  funext i
  have h := current_stretched g p μ 1 hq
  let v : Fin (q*1) := ⟨i.val,by omega⟩
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    exact h.exact 0 v (by simp [v,hi])
  · rw [if_neg hi]
    exact h.rest v (by
      intro hd
      exact not_le_of_gt (i.isLt.trans_le he) (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd))

theorem regular.clip (h : regular f g p s θ j j) (hj : 0 < j) (hq : j ≤ q) :
    regular f g p s θ q j := by
  unfold regular stateAt at h ⊢
  simp only [stretch,low g p s.mu (hj.trans_le hq) hq,low g p s.mu hj (le_refl j)] at h ⊢
  exact h

abbrev Pair (M : ℕ) := Fin M × Fin M
def rate {M : ℕ} (i : Pair M) := i.1.val+1
def span {M : ℕ} (P : ℕ) (i : Pair M) := min (i.2.val+1) (rate i * P)

theorem rate_pos (i : Pair M) : 0 < rate i := Nat.succ_pos _
theorem span_pos {P : ℕ} (h : 0 < P) (i : Pair M) : 0 < span P i :=
  lt_min (Nat.succ_pos _) (Nat.mul_pos (rate_pos i) h)

theorem reserve_of_pairs (h : ∀ i : Pair M,
    regular f g p s θ (rate i) (span s.prec.toNat i)) :
    Reserve f g p s θ M := by
  intro q hq j hj hm he
  have hp : 0 < s.prec.toNat := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at he; omega
  have aux (v : ℕ) (hv : 0 < v) (hl : v ≤ M) (ht : j ≤ v*s.prec.toNat) :
      regular f g p s θ v j := by
    let i : Pair M := (⟨v-1,by omega⟩,⟨j-1,by omega⟩)
    have hr : rate i = v := Nat.sub_add_cancel hv
    have hs : span s.prec.toNat i = j := by
      rw [span,hr,show i.2.val + 1 = j from Nat.sub_add_cancel hj,min_eq_left ht]
    exact hr ▸ hs ▸ h i
  rcases le_total q j with hqj|hjq
  · exact aux q hq (hqj.trans hm) he
  · exact (aux j hj hm (Nat.le_mul_of_pos_right _ hp)).clip hj hjq

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling.Change WSlope.Param

variable {K k J : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
  {n b t : ℕ} {P : J → Row n k → Prop}

def Pass (P : J → Row n k → Prop) (x y z : Row n k) : Prop :=
  ∀ i, P i x ∨ P i y → P i z

theorem move (hp : ∀ i, Controlled (P i) b) (x y : Row n k) (i : J) :
    Budget (fun z : Fin 1 → k => P i x ∨ P i y → P i (x + z 0 • (y - x))) b := by
  by_cases h : P i x ∨ P i y
  · apply Budget.mono ((hp i).line x (y-x) ?_) (fun _ h _ => h)
    rcases h with h|h
    · exact ⟨0,by simpa⟩
    · exact ⟨1,by simpa⟩
  exact ⟨1,one_ne_zero,by simp,fun _ _ h' => (h h').elim⟩

theorem common_step [Fintype J] (hp : ∀ i, Controlled (P i) b)
    (x y : Row n k) (S : Finset k) (hg : Fintype.card J * b < S.card) :
    ∃ a ∈ S, Pass P x y (x + a • (y-x)) := by
  obtain ⟨z,hz,h⟩ := budget_hit _ (budget_all (move hp x y)) S hg
  exact ⟨_,hz 0,h⟩

theorem replace_one [Fintype J] (hp : ∀ i, Controlled (P i) b)
    (x : Row n k) (hi : ∀ i, P i x) (j : Fin n)
    (S : Finset k) (hg : Fintype.card J * b < S.card) :
    ∃ a ∈ S, Pass P x x (Function.update x j a) := by
  let δ (i : Fin n) : WScaling.Polynomial.Poly 1 k :=
    if i = j then MvPolynomial.X 0 else MvPolynomial.C (x i)
  have hd (i) : (δ i).totalDegree ≤ 1 := by unfold δ; split <;> simp
  have he (z : Fin 1 → k) : point δ z = Function.update x j (z 0) := by
    ext i
    by_cases h : i = j <;> simp [point,δ,h,Function.update_apply]
  have hh : Touch (fun y => ∀ i, P i y) (Fintype.card J * b) x :=
    touch_all fun i => hp i x (hi i)
  have hc : point δ (fun _ => x j) = x := by rw [he]; exact Function.update_eq_self _ _
  have hb := Touch.restrict δ hd (fun _ => x j)
    (show Touch (fun y => ∀ i, P i y) (Fintype.card J*b) _ by rw [hc]; exact hh)
  obtain ⟨z,hz,ho⟩ := budget_hit _ hb S hg
  rw [he] at ho
  exact ⟨_,hz 0,fun i _ => ho i⟩

variable [DecidableEq k]
def pool (H : K → ℕ) (k : Type) [Field k] [DecidableEq k] [Work H k] (t : ℕ) : Finset k :=
  Finset.univ.image (fun i : Fin t => grid H i.val)

theorem pool_card (H : K → ℕ) (k : Type) [Field k] [DecidableEq k] [Work H k] (t : ℕ) :
    (pool H k t).card = t := by
  unfold pool
  rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (grid_inj H k h))]
  simp

omit [DecidableEq k] in
theorem height_step (x y : k) (i : Fin t) :
    hgt H (x + grid H i.val * (y-x)) ≤ hgt H x + (hgt H y + 2*t + 10) := by
  have he (a : k) : x + a * (y-x) = (1-a)*x+a*y := by ring
  rw [he]
  apply (hgt_add H ..).trans
  have h := hgt_grid H k i.val
  have ho := hgt_one H k
  have hs := hgt_sub H (1:k) (grid H i.val)
  have hu := hgt_mul H (1-grid H i.val) x
  have hv := hgt_mul H (grid H i.val) y
  omega

end Fast

end

/-!
# One numerical list covers every pinned chart of bounded width

A word gives a fixed number of label and grid-index pairs. The extra
label has no effect. Repetitions can add extra candidates, which are safe
because true lower bounds hold at every center.
-/

noncomputable section
namespace Fast
open Cost WScaling.Change WSlope.Global
open scoped Classical
variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
  {n w t a d : ℕ}

def volume (w n t : ℕ) := ((n+1)*t)^w

def scatter (H : K → ℕ) [Work H k] (x : Row n k)
    (p : Fin w → Fin (n+1) × Fin t) : Row n k :=
  fun i => x i + ∑ j, if (p j).1.val = i.val then grid H (p j).2.val - x i else 0

def word (w n t : ℕ) :
    (Fin w → Fin (n+1) × Fin t) ≃ Fin (volume w n t) :=
  (Equiv.piCongrRight (fun _ => finProdFinEquiv)).trans (radix _ _)

def cloud (H : K → ℕ) [Work H k] (w t : ℕ) (x : Row n k) (i : Fin (volume w n t)) :=
  scatter H x ((word w n t).symm i)

variable [DecidableEq k]

theorem cloud_covers (x : Row n k) {z : Row n k} (ht : 0 < t)
    (D : Set (Fin n)) [Fintype D] (hd : Fintype.card D ≤ w)
    (h : ∀ i, if i ∈ D then z i ∈ pool H k t else z i = x i) :
    ∃ i, cloud H w t x i = z := by
  have hv (i : D) : ∃ j : Fin t, grid H j.val = z i.val := by
    have hp := h i.val
    rw [if_pos i.property] at hp
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hp
    exact ⟨j,hj⟩
  choose u hu using hv
  obtain ⟨e⟩ : Nonempty (D ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let r (i : D) := (i.val.castSucc,u i)
  let p := Function.extend e r (fun _ => (Fin.last n,(⟨0,ht⟩ : Fin t)))
  have he (i : D) : p (e i) = r i := e.injective.extend_apply _ _ _
  have hc (i : Fin n) (j : Fin w) (hj : (p j).1.val = i.val) :
      ∃ hi : i ∈ D, e ⟨i,hi⟩ = j := by
    by_cases h : ∃ a, e a = j
    · obtain ⟨b,rfl⟩ := h
      rw [he] at hj
      have hbi : b.val = i := Fin.ext hj
      subst i
      exact ⟨b.property,rfl⟩
    · simp [p,h] at hj
      omega
  refine ⟨word _ _ _ p,?_⟩
  rw [cloud,Equiv.symm_apply_apply]
  funext i
  rw [scatter]
  by_cases hi : i ∈ D
  · let b : D := ⟨i,hi⟩
    rw [Finset.sum_eq_single (e b)]
    · rw [he,if_pos (show (r b).1.val = i.val from rfl),show (r b).2 = u b from rfl,hu]
      exact add_sub_cancel _ _
    · intro j _ hj
      exact if_neg fun hh => hj (hc i j hh).choose_spec.symm
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun hh => hi (hc i j hh).choose)),add_zero]
    symm; simpa only [if_neg hi] using h i

def width (a d : ℕ) := a+1 + (d+1)^(a+1)

theorem cloud_options {W : (b : ℕ) → Block b (Fin n) → Set (Fin n)}
    (light : Light d W) (x : Row n k) (ht : 0 < t) {z : Row n k}
    {j : Tasks a n} {m : Fin n} (h : z ∈ options W x m (pool H k t) j) :
    ∃ i, cloud H (width a d) t x i = z := by
  let y := assignment m j
  have hy : y.1.val ≤ a+1 := Nat.le_of_lt_succ y.1.isLt
  have hb := (light y.1.val y.2).trans
    (Nat.add_le_add hy (Nat.pow_le_pow_right (Nat.succ_pos d) hy))
  apply cloud_covers x ht (W _ y.2)ᶜ hb
  rw [options,pinList,Finset.mem_toList,Fintype.mem_piFinset] at h
  intro i
  have h₁ := h i
  change z i ∈ (if i ∈ W _ y.2 then {x i} else pool H k t) at h₁
  by_cases he : i ∈ W _ y.2 <;> simpa [he] using h₁

end Fast

end

noncomputable section
namespace Fast.Transfer
open Matrix MvPolynomial WeightedCube.Minor Weighted.Gauss WScaling.Change
open scoped Classical

variable {K L Γ Δ U I : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ] {u : Valuation K Γ} {v : Valuation L Δ} {φ : K →+* L}

theorem noisy_map (φ : K →+* L) (Y : I → MvPolynomial U K) (t : K) :
    noisy (MvPolynomial.map φ ∘ Y) (φ t) = MvPolynomial.map φ ∘ noisy Y t := by
  funext i
  simp only [Function.comp_apply,Weighted.Gauss.noisy,map_add,map_mul,map_X,map_C,map_rename]

theorem forward (hφ : Contract u v φ) {Y Z : I → MvPolynomial U K} {t : K}
    (ht : t ≠ 0)
    (h : Matches ((Gauge.ofVal u).poly U) C Y ((Gauge.ofVal u).poly U) C Z t) :
    Matches ((Gauge.ofVal v).poly U) C (MvPolynomial.map φ ∘ Y)
      ((Gauge.ofVal v).poly U) C (MvPolynomial.map φ ∘ Z) (φ t) := by
  intro f
  have hh (g : MvPolynomial I K) : norm u (aeval (noisy Y t) g) =
      norm u (aeval (noisy Z t) g) := by
    rw [← gauss_noisy,← gauss_noisy]
    exact h _
  rw [gauss_noisy,gauss_noisy,noisy_map,noisy_map]
  exact le_antisymm (norm_le hφ (independent_noise Z ht) (fun g => (hh g).le) f)
    (norm_le hφ (independent_noise Y ht) (fun g => (hh g).ge) f)

end Fast.Transfer

namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open Weighted.Gauss
variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n d a : ℕ}
    {p : Weight n} {s : State n k} {g : Poly n k} (l : Series r T)

theorem contract : Transfer.Contract (Time.valuation k) u l.emb := by
  intro a ha
  rw [← u.map_one,← l.emb.map_one]
  exact (l.emb_compare a 1).mpr (by rw [map_one]; exact ha)

theorem base_change [Fintype I] {e : I → Fin n} {σ : Fin n → Option I}
    {δ : Fin n → Poly n k} (h : (Time.model k).Prepared g p s d e σ δ)
    (hs : Valid (terms g) p s) (hd : ∀ i, degreeOf i g ≤ d) :
    l.Prepared g p s d e σ δ := by
  unfold Series.Prepared at h ⊢
  refine ⟨l.raised_stage hs hd h.stage.margin,h.labels,
    (Gauge.ofVal _).gauss_C,l.liftChart_integral _,?_⟩
  have ht := Transfer.forward (contract l)
    (zpow_ne_zero _ (Time.model k).nz) h.old
  have he : MvPolynomial.map (σ := Fin n) l.emb ∘ X = X := funext (map_X _)
  unfold OldTests Series.raised at ht ⊢
  rw [map_data,map_data,he,l.emb_chart,l.emb_profile hs,map_zpow₀,l.emb_time] at ht
  exact ht

theorem all_clocks {w : (b : ℕ) → Block b (Fin n) → Set (Fin n)} {θ : Fin n → k}
    (hs : Valid (terms g) p s) (hd : ∀ i, degreeOf i g ≤ d) (hp : (d : ℤ) < s.prec)
    (h1 : 1 ≤ d) (h : BalancedPins (Time.model k) g p s d a w θ) :
    l.Family g p s d a (pins w θ) := by
  intro b hb e
  exact base_change l (((Time.model k).balanced_iff hs hd hp h1 e (axes_pin _ _)).mp (h b hb e)) hs hd

end Fast

end
