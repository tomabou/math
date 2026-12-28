import WeightedEdmonds.Local.Initialization

/-!
Interpolation on the set of successful sample indices. The final
expression uses only scalar sums, products and divisions. Failed
samples contribute zero and are excluded from every denominator.
-/

noncomputable section
namespace WSlope.LocalEval
open MvPolynomial WScaling.Polynomial
variable {K I : Type} [Field K] [DecidableEq I]

def basis (G : Finset I) (z : I → K) (i : I) : Poly 1 K :=
  ∏ j ∈ G.erase i, (X 0 - C (z j)) * C (z i - z j)⁻¹

theorem basis_degree (G : Finset I) (z : I → K) {i : I} (hi : i ∈ G) :
    (basis G z i).totalDegree ≤ G.card - 1 := by
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans (b := ∑ _j ∈ G.erase i, (1 : ℕ))
  · apply Finset.sum_le_sum
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp [Finset.card_erase_of_mem hi]

theorem basis_eval (G : Finset I) {z : I → K} (hz : Function.Injective z)
    {j : I} (hj : j ∈ G) (i : I) :
    eval (fun _ => z j) (basis G z i) = if i = j then 1 else 0 := by
  rw [basis,map_prod]
  by_cases h : i = j
  · subst i
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i hi
    have hn : z j - z i ≠ 0 := sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hi).1.symm)
    simp [mul_inv_cancel₀ hn]
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,hj⟩)
    simp

omit [DecidableEq I] in
theorem roots {G : Finset I} {z : I → K} (hz : Function.Injective z)
    {p : Poly 1 K} (hp : ∀ i ∈ G, eval (fun _ => z i) p = 0) (hn : p ≠ 0) :
    G.card ≤ p.totalDegree := by
  classical
  by_contra h
  obtain ⟨x,hx,he⟩ := hit p hn (G.image z) (by
    rwa [Finset.card_image_of_injective _ hz,← not_le])
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp (hx 0)
  have hh : x = (fun _ => z i) := funext fun j => by
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact hei.symm
  exact he (hh.symm ▸ hp i hi)

def fit (G : Finset I) (z h : I → K) : Poly 1 K :=
  ∑ i ∈ G, C (h i) * basis G z i

theorem fit_eq {G : Finset I} {z h : I → K} (hz : Function.Injective z)
    {p : Poly 1 K} (hp : ∀ i ∈ G, h i = eval (fun _ => z i) p)
    (hd : p.totalDegree < G.card) : fit G z h = p := by
  have hh : (fit G z h).totalDegree ≤ G.card - 1 := by
    apply totalDegree_finsetSum_le
    intro i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact basis_degree G z hi
  have hv (j : I) (hj : j ∈ G) :
      eval (fun _ => z j) (fit G z h - p) = 0 := by
    rw [map_sub,fit,map_sum]
    simp only [map_mul, eval_C, basis_eval G hz hj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ j, if_pos hj, hp j hj, sub_self]
  by_contra h
  have hu := (roots hz hv (sub_ne_zero.mpr h)).trans (totalDegree_sub _ _)
  omega

variable [Fintype I] (ok : I → Prop) [DecidablePred ok]

def blend (z h : I → K) : K :=
  ∑ i, if ok i then h i * ∏ j, if ok j ∧ j ≠ i then
    (1-z j) * (z i - z j)⁻¹ else 1 else 0

theorem blend_eq (z h : I → K) :
    blend ok z h = eval (fun _ => 1) (fit (Finset.univ.filter ok) z h) := by
  rw [blend,fit,map_sum,← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval_C,basis,map_prod,← Finset.prod_filter]
  have he : Finset.univ.filter (fun j => ok j ∧ j ≠ i) = (Finset.univ.filter ok).erase i := by
    ext j
    simp [and_comm]
  rw [he]
  simp

theorem blend_with_exceptions {z h : I → K} (hz : Function.Injective z)
    {p q : Poly 1 K} (hq : q ≠ 0)
    (hg : ∀ i, eval (fun _ => z i) q ≠ 0 → ok i)
    (hp : ∀ i, ok i → h i = eval (fun _ => z i) p)
    (hd : q.totalDegree + p.totalDegree < Fintype.card I) :
    blend ok z h = eval (fun _ => 1) p := by
  have hb : (Finset.univ.filter (fun i => ¬ ok i)).card ≤ q.totalDegree := by
    apply roots hz _ hq
    intro i hi
    exact not_not.mp fun hn => (Finset.mem_filter.mp hi).2 (hg i hn)
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) ok
  rw [Finset.card_univ] at hc
  rw [blend_eq, fit_eq hz (fun i hi => hp i (Finset.mem_filter.mp hi).2) (by omega)]

end WSlope.LocalEval

end

/-!
A single coordinate move uses a bounded binomial expansion of the
translation coefficient, even when the ambient label set is large.
-/

noncomputable section
namespace WSlope.LocalEval
open MvPolynomial Global

variable {K μ : Type} [CommRing K] [DecidableEq μ] {d : ℕ}

theorem fixed_monomial (j : μ) (z : K) (m : μ →₀ ℕ) (h : m j = 0) :
    WeightedCube.shift (oneCoord j z) (monomial m 1) = monomial m 1 := by
  rw [monomial_eq,Finsupp.prod, map_mul,WeightedCube.shift_C,map_prod]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ≠ j := fun he => (Finsupp.mem_support_iff.mp hi) (he.symm ▸ h)
  rw [map_pow,WeightedCube.shift,eval₂Hom_X',oneCoord,if_neg hn,map_zero,add_zero]

def factor (u b : ℕ) (z : K) :=
  ∑ v ∈ Finset.range (b+1), (z^(b-v) * (b.choose v : K)) * (if v = u then 1 else 0)

theorem factor_eq (j : μ) (u b : ℕ) (z : K) :
    coeff (Finsupp.single j u) ((X j + C z)^b) = factor u b z := by
  rw [add_pow,coeff_sum,factor]
  apply Finset.sum_congr rfl
  intro v _
  have he :
      X j ^ v * C z ^ (b-v) * (b.choose v : MvPolynomial μ K) =
        C (z^(b-v) * (b.choose v : K)) * X j ^ v := by
    rw [map_mul,map_pow,map_natCast]
    ring
  simp only [he,coeff_C_mul,coeff_X_pow,(Finsupp.single_injective j).eq_iff]

variable [Fintype μ]

theorem shiftEntry_eq (j : μ) (z : K) (a : Exponents μ d) (b : Fin (d+1)) :
    shiftEntry (box μ d) (oneCoord j z) a (Function.update a j b) =
      factor (a j).val b.val z := by
  let t := (box μ d a).erase j
  have ha : box μ d a = t + Finsupp.single j (a j).val :=
    (Finsupp.erase_add_single j (box μ d a)).symm
  have hb : box μ d (Function.update a j b) = t + Finsupp.single j b.val := by
    apply Finsupp.ext
    intro i
    by_cases hi : i = j
    · subst i
      simp [t,box_apply]
    · simp [t,box_apply,Function.update_of_ne hi,Finsupp.erase_ne hi,
        Ne.symm hi]
  have hm : t j = 0 := Finsupp.erase_same
  rw [shiftEntry,hb,ha,monomial_add_single,map_mul,fixed_monomial _ _ _ hm,map_pow,
    WeightedCube.shift,eval₂Hom_X',oneCoord,if_pos rfl,coeff_monomial_mul,one_mul]
  exact factor_eq j _ _ z

theorem row_eq (j : μ) (z : K) (a : Exponents μ d) (v : Fin (d+1) → K) :
    singleRow j z a v = ∑ b, factor (a j).val b.val z * v b := by
  simp only [singleRow,shiftEntry_eq]

end WSlope.LocalEval

end

/-!
Finite scalar formulas for the coefficients of a local test.

A term carries two precision exponents and a monomial in the noise variables.
The test is expanded once for each of its monomials.  A monomial of mass b
chooses exactly b summands.  No computation in a polynomial ring is needed.
-/

noncomputable section

namespace WSlope.LocalEval

open MvPolynomial

variable {σ τ β K : Type} [CommRing K]

abbrev Key (σ : Type) := ℕ × ℕ × (σ →₀ ℕ)

def atom (a : Key σ) (c : K) : Plane σ K :=
  Polynomial.C (Polynomial.C (monomial a.2.2 c) * Polynomial.X ^ a.2.1) *
    Polynomial.X ^ a.1

theorem atom_zero (c : K) : atom (0 : Key σ) c = scalar c := by
  simp [atom, scalar, monomial_zero']

theorem atom_mul (a b : Key σ) (c d : K) :
    atom a c * atom b d = atom (a+b) (c*d) := by
  simp only [atom, Prod.fst_add, Prod.snd_add, pow_add, ← monomial_mul,
    map_mul]
  ring

theorem atom_prod (s : Finset β) (a : β → Key σ) (c : β → K) :
    (∏ j ∈ s, atom (a j) (c j)) = atom (∑ j ∈ s, a j) (∏ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [atom_zero]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj, ih, atom_mul]

def read (a : Key σ) (p : Plane σ K) : K :=
  coeff a.2.2 ((p.coeff a.1).coeff a.2.1)

theorem read_atom [DecidableEq σ] (a b : Key σ) (c : K) :
    read a (atom b c) = if a = b then c else 0 := by
  obtain ⟨i,j,m⟩ := a
  obtain ⟨i',j',m'⟩ := b
  simp only [read,atom,Polynomial.coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      simp [coeff_monomial,eq_comm]
    · simp [hj]
  · simp [hi]

theorem read_sum (a : Key σ) (s : Finset β) (p : β → Plane σ K) :
    read a (∑ j ∈ s, p j) = ∑ j ∈ s, read a (p j) := by
  simp only [read, Polynomial.finset_sum_coeff, coeff_sum]

abbrev Slot (m : σ →₀ ℕ) := (i : σ) × Fin (m i)

variable [Fintype σ] [DecidableEq σ] [Fintype τ]

def factors (k : σ → τ → Key σ) (v : σ → τ → K) (i : σ) : Plane σ K :=
  ∑ j, atom (k i j) (v i j)

def monKey (k : σ → τ → Key σ) {m : σ →₀ ℕ} (p : Slot m → τ) : Key σ :=
  ∑ a, k a.1 (p a)

def monVal (v : σ → τ → K) {m : σ →₀ ℕ} (p : Slot m → τ) (c : K) : K :=
  c * ∏ a, v a.1 (p a)

theorem eval_monomial (k : σ → τ → Key σ) (v : σ → τ → K)
    (m : σ →₀ ℕ) (c : K) :
    eval₂Hom scalar (factors k v) (monomial m c) =
      ∑ p : Slot m → τ, atom (monKey k p) (monVal v p c) := by
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have he : (∏ x, factors k v x ^ m x) =
      ∏ a : Slot m, ∑ j, atom (k a.1 j) (v a.1 j) := by
    rw [Fintype.prod_sigma]
    simp [factors]
  rw [he, Fintype.prod_sum (κ := fun _ => τ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [atom_prod Finset.univ (fun a : Slot m => k a.1 (p a)) (fun a => v a.1 (p a)),
    ← atom_zero (σ := σ) c, atom_mul, zero_add]
  rfl

def scalarRow (k : σ → τ → Key σ) (v : σ → τ → K)
    (f : Test σ K) (a : Key σ) : K :=
  ∑ m ∈ f.support, ∑ p : Slot m → τ,
    if a = monKey k p then monVal v p (coeff m f) else 0

theorem scalarRow_eq (k : σ → τ → Key σ) (v : σ → τ → K)
    (f : Test σ K) (a : Key σ) :
    scalarRow k v f a = read a (eval₂Hom scalar (factors k v) f) := by
  have h : eval₂Hom scalar (factors k v) f =
      ∑ m ∈ f.support, eval₂Hom scalar (factors k v) (monomial m (coeff m f)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [h,read_sum]
  simp only [scalarRow,eval_monomial,read_sum,read_atom]

end WSlope.LocalEval

end

/-! Scalar expansion of every coefficient used by the numerical algorithm. -/

noncomputable section
namespace WSlope.LocalEval

open MvPolynomial
variable {σ K : Type} [CommRing K] {P d : ℕ}

abbrev Terms (P d : ℕ) := (Fin P ⊕ Pos P d) ⊕ Unit

def key (u v : ℕ) (x : σ) : Terms P d → Key σ
  | .inl (.inl b) => (u * b.val,0,0)
  | .inl (.inr j) => (ord j * u + v * deg j, deg j, 0)
  | .inr _ => (u * P,0,Finsupp.single x 1)

def data (s : Slice P σ K) (B : Table P d (σ → K)) (x : σ) : Terms P d → K
  | .inl (.inl b) => s b x
  | .inl (.inr j) => B j x
  | .inr _ => 1

theorem scalar_atom (i j : ℕ) (c : K) :
    atom (i,j,(0 : σ →₀ ℕ)) c =
      scalar c * ((externalVar : Plane σ K) ^ j * Polynomial.X ^ i) := by
  simp only [atom, monomial_zero',scalar,RingHom.comp_apply, externalVar,map_mul,map_pow,
    mul_assoc]

theorem noise_atom (i : ℕ) (x : σ) :
    atom (i,0,Finsupp.single x 1) (1 : K) = Polynomial.X ^ i * noise x := by
  simp only [atom, pow_zero, mul_one, noise, X]
  exact mul_comm _ _

theorem input_eq (u v : ℕ) (s : Slice P σ K) (B : Table P d (σ → K)) (x : σ) :
    factors (key u v) (data s B) x =
      body (Polynomial.X ^ u) (externalVar * Polynomial.X ^ v) s B x +
        (Polynomial.X ^ u) ^ P * noise x := by
  simp only [factors,Fintype.sum_sum_type,key,data,Fintype.sum_unique,
    scalar_atom,noise_atom,pow_zero,one_mul,body,← pow_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,← pow_mul, Nat.mul_comm (ord j) u, pow_add]
  ring

variable [Fintype σ] [DecidableEq σ]

def value (u v : ℕ) (s : Slice P σ K) (B : Table P d (σ → K)) (f : Test σ K)
    (k n : ℕ) (m : σ →₀ ℕ) :=
  scalarRow (key u v) (data s B) f (k,n,m)

theorem value_eq (u v : ℕ) (s : Slice P σ K) (B : Table P d (σ → K)) (f : Test σ K)
    (k n : ℕ) (m : σ →₀ ℕ) :
    value u v s B f k n m =
      coeff m (((atTable (Polynomial.X ^ u) (externalVar * Polynomial.X ^ v)
        s B f).coeff k).coeff n) := by
  unfold value
  rw [scalarRow_eq, funext (input_eq u v s B)]
  rfl

def center (s : Slice P σ K) (f : Test σ K) (k : ℕ) (m : σ →₀ ℕ) :=
  value 1 0 s (d := 0) 0 f k 0 m

theorem center_eq (s : Slice P σ K) (f : Test σ K) (k : ℕ) (m : σ →₀ ℕ) :
    center s f k m = coeff m ((atCenter s f).coeff k) := by
  rw [center,value_eq, pow_one,pow_zero,mul_one,
    ← center_table s (0 : Table P 0 (σ → K))]
  simp [centerMap]

def right (s : Slice P σ K) (B : Table P d (σ → K)) (i : Pos P d)
    (f : Test σ K) (e : ℕ) (m : σ →₀ ℕ) :=
  value (deg i) (gap i) s B f (deg i * e) (deg i) m

theorem right_eq (s : Slice P σ K) (B : Table P d (σ → K)) (i : Pos P d)
    (f : Test σ K) (e : ℕ) (m : σ →₀ ℕ) :
    right s B i f e m = coeff m ((observation s B i f e).coeff (deg i)) := by
  rw [right,value_eq]
  rfl

end WSlope.LocalEval

end

/-! Derivative entries and their bounded enumeration, in every characteristic. -/

noncomputable section
namespace WSlope.LocalEval

open MvPolynomial
variable {σ K : Type} [Fintype σ] [DecidableEq σ] [CommRing K] {P d ℓ : ℕ}

theorem noise_key {u v : ℕ} {m : σ →₀ ℕ} (p : Slot m → Terms P d) (x : σ) :
    (monKey (key u v) p).2.2 x ≤ mass m := by
  rw [monKey, Prod.snd_sum, Prod.snd_sum, Finsupp.finset_sum_apply]
  apply le_trans (b := ∑ _a : Slot m, 1)
  · apply Finset.sum_le_sum
    intro a _
    rcases p a with (b | j) | _
    · simp [key]
    · simp [key]
    · simp [key, Finsupp.single_apply]
      split <;> simp
  · simp [mass]

theorem center_bound {s : Slice P σ K} {f : Test σ K}
    (h : ∀ m ∈ f.support, mass m ≤ ℓ)
    {k : ℕ} {a : σ →₀ ℕ} (hn : center s f k a ≠ 0) (x : σ) : a x ≤ ℓ := by
  unfold center value scalarRow at hn
  obtain ⟨m,hm,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨p,_,hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  split at hg
  · next he =>
    have ha := congrArg (fun a : Key σ => a.2.2) he
    change a = _ at ha
    rw [ha]
    exact (noise_key p x).trans (h m hm)
  · contradiction

omit [Fintype σ] in
theorem tangent_coeff (g : Test σ K) (x : σ) (a : σ →₀ ℕ) :
    coeff a (tangent g (unitVec K x)) =
      ((a x + 1 : ℕ) : K) * coeff (Finsupp.single x 1 + a) g := by
  rw [tangent_unit,← coeff_X_mul, g.as_sum, map_sum, Finset.mul_sum, coeff_sum, coeff_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial,nsmul_eq_mul]
  split
  · next he =>
    subst m
    simp [add_comm]
  · simp

theorem tangent_bound {s : Slice P σ K} {f : Test σ K}
    (h : ∀ m ∈ f.support, mass m ≤ ℓ)
    {k : ℕ} {a : σ →₀ ℕ} {x : σ}
    (hn : a ∈ (tangent ((atCenter s f).coeff k) (unitVec K x)).support) :
    a ∈ Set.range ⇑(box σ ℓ) := by
  have hc := mem_support_iff.mp hn
  rw [tangent_coeff] at hc
  have he := right_ne_zero_of_mul hc
  rw [← center_eq] at he
  apply (box_range a).mpr
  intro y
  have hu := center_bound h he y
  rw [Finsupp.add_apply] at hu
  exact (Nat.le_add_left _ _).trans hu

theorem center_nonzero {s : Slice P σ K} {f : Test σ K}
    (h : ∀ m ∈ f.support, mass m ≤ ℓ) (k : ℕ) :
    (atCenter s f).coeff k ≠ 0 ↔ ∃ r : Exponents σ ℓ, center s f k (box σ ℓ r) ≠ 0 := by
  constructor
  · intro hn
    obtain ⟨a,ha⟩ := support_nonempty.mpr hn
    have he := mem_support_iff.mp ha
    rw [← center_eq] at he
    obtain ⟨r,hr⟩ := (box_range a).mpr (center_bound h he)
    exact ⟨r,hr.symm ▸ he⟩
  · rintro ⟨a,hc⟩ he
    apply hc
    rw [center_eq, he, coeff_zero]

end WSlope.LocalEval

end

/-!
The row indices in a response minor have a fixed, data-independent range.
Each entry is a finite scalar sum from the previous module. The same
numerical minor can be reused at every slope of a line.
-/

noncomputable section

namespace WSlope.LocalEval

open MvPolynomial
open scoped Matrix

variable {σ ι K : Type} [Fintype σ] [DecidableEq σ] [Field K]
  {P d ℓ : ℕ} (known : σ → Prop) [DecidablePred known]

abbrev Choice (ι : Type) (ℓ : ℕ) := Missing known → ι × Exponents σ ℓ

variable {known}

def mi (q : Choice known ι ℓ) (i : Missing known) : ι := (q i).1

def me (q : Choice known ι ℓ) (i : Missing known) : σ →₀ ℕ := box σ ℓ (q i).2

def jac (s : Slice P σ K) (f : ι → Test σ K) (e : ι → ℕ) (q : Choice known ι ℓ) :
    Matrix (Missing known) (Missing known) K :=
  fun i j => ((me q i j.val + 1 : ℕ) : K) *
    center s (f (mi q i)) (e (mi q i)) (Finsupp.single j.val 1 + me q i)

omit [DecidablePred known] in
theorem jac_eq (s : Slice P σ K) (f : ι → Test σ K) (e : ι → ℕ)
    (q : Choice known ι ℓ) :
    jac s f e q = systemMatrix known (mi q) (me q) (knownReduced s f e) := by
  ext i j
  unfold jac
  rw [center_eq,← tangent_coeff]
  rfl

def Passes (ℓ : ℕ) (known : σ → Prop) [DecidablePred known] (s : Slice P σ K)
    (f : ι → Test σ K) (e : ι → ℕ) :=
  ∃ q : Choice known ι ℓ, (jac s f e q).det ≠ 0

theorem passes_iff [Fintype ι] [DecidableEq ι]
    {s : Slice P σ K} {f : ι → Test σ K} {e : ι → ℕ}
    (h : ∀ i, ∀ m ∈ (f i).support, mass m ≤ ℓ) :
    Passes ℓ known s f e ↔ Good known (knownReduced s f e) := by
  constructor
  · rintro ⟨q,hq⟩
    rw [jac_eq] at hq
    exact matrix_good known _ _ _ (isUnit_iff_ne_zero.mpr hq)
  · intro hg
    obtain ⟨row,expo,hu⟩ := exists_minor known _ hg
    have hv := minor_visible known _ row expo hu
    have he (i : Missing known) : expo i ∈ Set.range ⇑(box σ ℓ) := by
      obtain ⟨j,hj⟩ := hv i
      exact tangent_bound (s := s) (k := e (row i)) (h (row i)) hj
    choose v hv using he
    let q : Choice known ι ℓ := fun i => (row i,v i)
    have hm : me q = expo := funext hv
    refine ⟨q,?_⟩
    rw [jac_eq,hm]
    exact hu.ne_zero

def rhs (s : Slice P σ K) (B : Table P d (σ → K)) (i : Pos P d)
    (f : ι → Test σ K) (e : ι → ℕ) (q : Choice known ι ℓ) :
    Missing known → K :=
  fun j => right s B i (f (mi q j)) (e (mi q j)) (me q j)

omit [DecidablePred known] in
theorem rhs_eq (s : Slice P σ K) (B : Table P d (σ → K)) (i : Pos P d)
    (f : ι → Test σ K) (e : ι → ℕ) (q : Choice known ι ℓ) :
    rhs s B i f e q = selectRhs known (mi q) (me q) (readLine s f e B i).2 := by
  funext j
  exact right_eq _ _ _ _ _ _

def restore (s : Slice P σ K) (B : Table P d (σ → K)) (i : Pos P d)
    (f : ι → Test σ K) (e : ι → ℕ) (q : Choice known ι ℓ) : σ → K :=
  B i - fromMissing known ((jac s f e q)⁻¹ *ᵥ rhs s B i f e q)

theorem restore_eq {s : Slice P σ K} {B H : Table P d (σ → K)} {i : Pos P d}
    {f : ι → Test σ K} {e : ι → ℕ} (q : Choice known ι ℓ)
    (hl : RawLower s H (fun _ => 0) f e)
    (he : ∀ j, Earlier j i → B j = H j)
    (ha : Agrees known B H) (hq : (jac s f e q).det ≠ 0) :
    restore s B i f e q = H i := by
  obtain ⟨G,hn⟩ := factor_tests s H (fun _ => 0) f e hl
  have ht : Bounds s H f e G := by
    intro r
    rw [← Global.no_tail]
    exact hn r
  have hr := readLine_eq i s B H he f e G ht
  rw [jac_eq,knownReduced_eq ht] at hq
  rw [restore,jac_eq,rhs_eq,hr,knownReduced_eq ht]
  change B i - matrixSolve known (mi q) (me q) (reducedTests G)
    (response (reducedTests G) (delta B H i)) = _
  rw [matrixSolve_eq known _ _ _ (isUnit_iff_ne_zero.mpr hq) _ (delta_supported ha i)]
  change B i - (B i - H i) = H i
  exact sub_sub_cancel _ _

end WSlope.LocalEval

end

/-!
An alternative to sorting slope positions. A pass indexed by r fills
all positions with exactly r predecessors. The count uses only bounded
integer sums and comparisons; P*d passes suffice. At all times each
stored entry is either zero or the corresponding exact coefficient.
-/

noncomputable section
namespace WSlope.LocalEval

variable {σ ι K : Type} {P d ℓ : ℕ}

instance earlierDecidable (i j : Pos P d) : Decidable (Earlier i j) := by
  unfold Earlier
  infer_instance

def predecessors (i : Pos P d) := Finset.univ.filter (fun j => Earlier j i)

def priority (i : Pos P d) := (predecessors i).card

theorem priority_eq (i : Pos P d) :
    priority i = ∑ b : Fin P, ∑ a : Fin d, if Earlier (b,a) i then 1 else 0 := by
  rw [priority,predecessors,Finset.card_filter]
  exact Fintype.sum_prod_type _

theorem earlier_irr (i : Pos P d) : ¬ Earlier i i := by
  unfold Earlier
  omega

theorem earlier_trans {i j k : Pos P d} (hi : Earlier i j) (hj : Earlier j k) :
    Earlier i k := by
  by_contra hk
  have hi' : Ahead i j := by
    unfold Earlier at hi
    unfold Ahead
    omega
  exact ((ahead_iff k j).mp (ahead_trans k i j ((ahead_iff k i).mpr hk) hi')) hj

theorem priority_lt (i : Pos P d) : priority i < P*d := by
  have h : predecessors i ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun he => ?_⟩
    exact earlier_irr i (Finset.mem_filter.mp (he (Finset.mem_univ i))).2
  simpa [priority,Pos] using Finset.card_lt_card h

theorem priority_mono {j i : Pos P d} (h : Earlier j i) : priority j < priority i := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      earlier_trans (Finset.mem_filter.mp hk).2 h⟩
  · intro he
    exact earlier_irr j (Finset.mem_filter.mp (he (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j,h⟩))).2

variable [Field K] (known : σ → Prop) [DecidablePred known]

def partialTable (H : Table P d (σ → K)) (r : ℕ) : Table P d (σ → K) :=
  fun i x => if known x ∨ priority i < r then H i x else 0

theorem partial_end (H : Table P d (σ → K)) :
    partialTable known H (P*d) = H := by
  funext i x
  exact if_pos (Or.inr (priority_lt i))

variable [Fintype σ] [DecidableEq σ] {known}

theorem partial_step {s : Slice P σ K} {H : Table P d (σ → K)}
    {f : ι → Test σ K} {e : ι → ℕ} (q : Choice known ι ℓ)
    (hl : RawLower s H (fun _ => 0) f e)
    (hq : (jac s f e q).det ≠ 0) (r : ℕ) (i : Pos P d) :
    partialTable known H (r+1) i =
      if priority i = r then restore s (partialTable known H r) i f e q
      else partialTable known H r i := by
  by_cases hr : priority i = r
  · subst r
    rw [if_pos rfl,restore_eq q hl _ _ hq]
    · funext x
      exact if_pos (Or.inr (Nat.lt_succ_self _))
    · intro j hj
      funext x
      exact if_pos (Or.inr (priority_mono hj))
    · intro j x hx
      exact if_pos (Or.inl hx)
  · rw [if_neg hr]
    funext x
    simp only [partialTable, show priority i < r+1 ↔ priority i < r by omega]

end WSlope.LocalEval

end

/-!
The same order vector can be used throughout a numerical sweep.
Ranks may drop after moving, so success of each point is tested before
computing any dependent entries. A single polynomial bounds all omissions.
-/

noncomputable section
namespace WSlope.LocalEval
open Global Param MvPolynomial
variable {μ K ι : Type} [Field K] [DecidableEq K] [Fintype μ] [DecidableEq μ]
  {s d P : ℕ}

def orders (sys : System s d ι K) (A : Full P d μ K) (e : Block s μ) :=
  readOrder (centerPart e (observe s A)) sys.tests sys.peers sys.bound

theorem orders_spec {sys : System s d ι K} {A : Full P d μ K}
    (hc : Certified sys A) (e : Block s μ) : CertifiedAt sys A e (orders sys A e) := by
  obtain ⟨a,ha⟩ := hc.2 e
  have hl := Init.center_lower (sys := sys) ha.lower 0
  rw [moved_zero] at hl
  let S := centerPart e (observe s A)
  have he : orders sys A e = a := by
    funext i
    have ht : occupied S sys.tests sys.peers i (a i) = true := by
      obtain ⟨j,hj,hn⟩ := ha.attained i
      apply List.any_eq_true.mpr
      refine ⟨j,hj,decide_eq_true ?_⟩
      rw [← ha.common i j hj]
      exact hn
    have hz (k : ℕ) (hk : k < a i) : occupied S sys.tests sys.peers i k ≠ true := by
      intro h
      obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp h
      exact of_decide_eq_true hj' (hl j k (by rw [ha.common i j hj]; exact hk))
    unfold orders readOrder
    rw [first_true (Init.order_limit ha hc.1 i) ht hz]
    rfl
  rw [he]
  exact ha

def Works (sys : System s d ι K) (A : Full P d μ K) (r : μ → K) : Prop :=
  s < Fintype.card μ → ∀ e, Good (Known s d)
    (knownReduced (centerPart e (observe s (moved A r))) sys.tests (orders sys A e))

theorem work_lower {sys : System s d ι K} {A : Full P d μ K}
    (hc : Certified sys A) (r : μ → K) (e : Block s μ) (j : μ) (hj : j ∉ Set.range e) :
    RawLower (centerPart e (observe s (moved A r))) (positivePart j e (moved A r))
      (fun _ => 0) sys.tests (orders sys A e) :=
  lower_at_origin _ e sys.tests _ ((orders_spec hc e).lower.moved r) j hj

variable [Fintype ι]

def allowance (m : ℕ) (sys : System s d ι K) :=
  m ^ s * (Fintype.card (Missing (Known s d)) * (testDegree sys.tests * (m*d)))

theorem work_guard {sys : System s d ι K} {A : Full P d μ K}
    (hc : s < Fintype.card μ → Certified sys A) :
    GuardAt 0 (Works sys A) (allowance (Fintype.card μ) sys) := by
  by_cases hs : s < Fintype.card μ
  · let D := testDegree sys.tests * (Fintype.card μ * d)
    let g (e : Block s μ) := lead A e sys.tests (orders sys A e)
    have hg (e : Block s μ) :
        GuardAt 0 (fun r => Good (Known s d) (mapTests (eval r) (g e)))
          (Fintype.card (Missing (Known s d)) * D) := by
      apply guard_good (Known s d) (g e) (lead_degree A e sys.tests (orders sys A e))
      unfold g
      rw [lead_eval, moved_zero]
      exact (orders_spec (hc hs) e).good
    obtain ⟨f,hf,hd,hw⟩ := guard_all hg
    refine ⟨f,hf,hd.trans (Nat.mul_le_mul_right _ card_blocks),?_⟩
    intro r hr _ e
    rw [← lead_eval]
    exact hw r hr e
  · exact ⟨1,by simp,by simp,fun _ _ h => False.elim (hs h)⟩

end WSlope.LocalEval

end

/-!
Sample numerical rays through the known chart. Track a boolean flag
for each sample and stop using a sample if any required minor vanishes.
The output along the ray has degree at most m*d, and at most
m*allowance samples can stop. All divisions are scalar field operations.
-/

noncomputable section
namespace WSlope.LocalEval
open MvPolynomial Global Param WScaling.Polynomial
variable {K ι : Type} [Field K] {n s d P : ℕ}

def cut (v : Fin n → K) (r : ℕ) : Fin n → K :=
  fun i => if i.val < r then v i else 0

def ray (v : Fin n → K) (t : K) : Fin n → K := fun i => t * v i

theorem ray_segment (v : Fin n → K) (t : K) :
    ray v t = Param.Init.segment 0 v t := by
  funext i
  simp [ray,Param.Init.segment]

@[simp] theorem ray_one (v : Fin n → K) : ray v 1 = v := by
  funext i
  simp [ray]

@[simp] theorem ray_zero (v : Fin n → K) : ray v 0 = 0 := by
  funext i
  simp [ray]

@[simp] theorem prefix_zero (v : Fin n → K) : cut v 0 = 0 := by
  funext i
  simp [cut]

@[simp] theorem prefix_end (v : Fin n → K) : cut v n = v := by
  funext i
  exact if_pos i.isLt

theorem prefix_succ (v : Fin n → K) (j : Fin n) :
    cut v (j.val+1) = oneCoord j (v j) + cut v j.val := by
  funext i
  by_cases h : i = j
  · subst i
    simp [cut,oneCoord]
  · have hne := Fin.val_ne_of_ne h
    simp [cut, oneCoord, h, show i.val < j.val+1 ↔ i.val < j.val by omega]

theorem prefix_ray (v : Fin n → K) (t : K) (r : ℕ) :
    cut (ray v t) r = ray (cut v r) t := by
  funext i
  simp [cut,ray, mul_ite]

def target (A : Full P d (Fin n) K) (v : Fin n → K)
    (b : Fin P) (a : Exponents (Fin n) d) : Poly 1 K :=
  Param.Init.onSegment 0 v (genericTable A b a)

theorem target_degree (A : Full P d (Fin n) K) (v : Fin n → K)
    (b : Fin P) (a : Exponents (Fin n) d) :
    (target A v b a).totalDegree ≤ n*d := by
  apply (Param.Init.segment_degree _ _ _).trans
  simpa using generic_degree A b a

theorem target_eval (A : Full P d (Fin n) K) (v : Fin n → K)
    (b : Fin P) (a : Exponents (Fin n) d) (t : K) :
    eval (fun _ => t) (target A v b a) = moved A (ray v t) b a := by
  rw [target,Param.Init.eval_segment,← ray_segment]
  exact congrFun (congrFun (genericTable_at (RingHom.id K) (ray v t) A) b) a

variable [DecidableEq K]

def Live (sys : System s d ι K) (A : Full P d (Fin n) K) (v : Fin n → K) (r : ℕ) :=
  ∀ j : Fin n, j.val < r → Works sys A (cut v j.val)

theorem live_zero (sys : System s d ι K) (A : Full P d (Fin n) K) (v : Fin n → K) :
    Live sys A v 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem live_succ (sys : System s d ι K) (A : Full P d (Fin n) K) (v : Fin n → K)
    (j : Fin n) :
    Live sys A v (j.val+1) ↔ Live sys A v j.val ∧ Works sys A (cut v j.val) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),h j (Nat.lt_succ_self _)⟩
  · intro h i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|he
    · exact h.1 i hlt
    rw [he]
    exact h.2

variable [Fintype ι]

def samples (n : ℕ) (sys : System s d ι K) := n * allowance n sys + n*d + 1

theorem live_guard {sys : System s d ι K} {A : Full P d (Fin n) K}
    (hc : s < n → Certified sys A) (v : Fin n → K) :
    ∃ f : Poly 1 K, f ≠ 0 ∧ f.totalDegree ≤ n * allowance n sys ∧
      ∀ t, eval (fun _ => t) f ≠ 0 → Live sys A (ray v t) n := by
  have h := work_guard (sys := sys) (A := A) (by simpa using hc)
  rw [Fintype.card_fin] at h
  obtain ⟨g,hg,hd,hh⟩ := h
  let p := fun j : Fin n => Param.Init.onSegment 0 (cut v j.val) g
  have he (t : K) (j : Fin n) :
      eval (fun _ => t) (p j) = eval (cut (ray v t) j.val) g := by
    rw [prefix_ray, ray_segment, Param.Init.eval_segment]
  refine ⟨∏ j, p j, Finset.prod_ne_zero_iff.mpr ?_,?_,?_⟩
  · intro i _ h0
    have h1 := he 0 i
    rw [h0,map_zero,ray_zero] at h1
    have hp : cut (0 : Fin n → K) i.val = 0 := by funext j; simp [cut]
    rw [hp] at h1
    exact hg h1.symm
  · apply (totalDegree_finset_prod _ _).trans
    have h2 (j : Fin n) : (p j).totalDegree ≤ allowance n sys :=
      (Param.Init.segment_degree _ _ _).trans hd
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h2 j)
  · intro t ht i _
    rw [map_prod] at ht
    apply hh
    rw [← he]
    exact Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ _)

end WSlope.LocalEval

end
