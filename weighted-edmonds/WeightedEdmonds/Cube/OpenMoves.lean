import WeightedEdmonds.Cube.FunctionFields

/-!
# A joint Gauss readout for two independent blocks

The two readouts use one rational function field. The scalar map of
the outer block agrees with the readout of the inner block. Their
coefficientwise criterion holds at every threshold in the value group.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss Table

variable {K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) (U I : Type)

theorem split_all (p : MvPolynomial (U ⊕ I) K) (c : Γ) :
    norm u p ≤ c ↔ ∀ a, norm u (coeff a (sumAlgEquiv K U I p)) ≤ c := by
  classical
  constructor
  · intro h a
    obtain ⟨d,hd⟩ := attains u p
    exact ((split_le u p _).mp hd.le a).trans (hd.ge.trans h)
  · intro h
    let q := sumAlgEquiv K U I p
    obtain ⟨a,_,ha⟩ := (insert (0 : U →₀ ℕ) q.support).exists_max_image
      (fun a => norm u (coeff a q)) (Finset.insert_nonempty _ _)
    obtain ⟨b,hb⟩ := attains u (coeff a q)
    refine le_trans ?_ (h a)
    change norm u p ≤ norm u (coeff a q)
    rw [hb,split_le]
    intro d
    by_cases hd : d ∈ q.support
    · exact (ha d (Finset.mem_insert_of_mem hd)).trans hb.le
    · change norm u (coeff d q) ≤ _
      rw [notMem_support_iff.mp hd,norm_zero]
      exact zero_le'

def joint : MvPolynomial U (MvPolynomial I K) →+* RF (U ⊕ I) K :=
  (incl _).comp (sumAlgEquiv K U I).symm.toRingEquiv.toRingHom

theorem joint_C (p : MvPolynomial I K) :
    joint U I (C p) = incl _ (rename Sum.inr p) := by
  apply congrArg (incl _)
  apply (sumAlgEquiv K U I).injective
  change sumAlgEquiv K U I ((sumAlgEquiv K U I).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr K U I) p).symm

theorem joint_orders : Read.Orders (joint U I) (Valued.ord (extVal r (U ⊕ I))) := by
  intro p q
  change extVal r _ (joint U I p) ≤ OrderDual.ofDual q ↔
    ∀ d, extVal r _ (joint U I (C (coeff d p))) ≤ OrderDual.ofDual q
  simp only [joint_C,map_incl,norm_rename_right]
  change extVal r _ (incl _ ((sumAlgEquiv K U I).symm p)) ≤ _ ↔ _
  rw [map_incl,split_all,AlgEquiv.apply_symm_apply]

theorem inner_orders :
    Read.Orders ((joint U I).comp C) (Valued.ord (extVal r (U ⊕ I))) := by
  intro p q
  change extVal r _ (joint U I (C p)) ≤ OrderDual.ofDual q ↔
    ∀ d, extVal r _ (joint U I (C (C (coeff d p)))) ≤ OrderDual.ofDual q
  simp only [joint_C,map_incl,norm_rename_right,norm_C]
  exact norm_le_iff _

def readOuter : Read U (MvPolynomial I K) (extVal r (U ⊕ I)).integer :=
  Read.ofOrders (order_compares _) (joint U I) (joint_orders r U I)

def readInner : Read I K (extVal r (U ⊕ I)).integer :=
  Read.ofOrders (order_compares _) ((joint U I).comp C) (inner_orders r U I)

theorem agree : (readOuter r U I).scalar = (readInner r U I).ψ := rfl

theorem base : (readOuter r U I).base = const (U ⊕ I) := by
  ext a
  change joint U I (C (C a)) = _
  rw [joint_C,rename_C]
  rfl

theorem base_order :
    Valued.ord (extVal r (U ⊕ I)) ∘ (readOuter r U I).base = Valued.ord u := by
  rw [base]
  exact funext fun a => congrArg OrderDual.toDual (map_const r _ a)

end WeightedCube.Vars

end

/-!
# A minor as a bounded-degree polynomial in a center move

Each symbolic coefficient has individual degree at most n times the test
degree. Taking a determinant multiplies this bound by the number of rows.
The proof uses the actual noisy polynomial valuation score and arbitrary
bases, so the optimum is attained by a minor of the same form.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

variable {Ω L Γ I J : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (A R D : Finset Ω)
    (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L) (s : L)
    (x : D → u.integer)

def after (i : Ω) := moved u b (extend D x) i

theorem after_zero : after u D b 0 = b := by
  funext i
  by_cases h : i ∈ D <;> simp [after,moved,extend,h]

theorem after_back (w : Ω → u.integer) (h : ∀ i ∉ D, w i = 0) :
    after u D b (w ∘ Subtype.val) = moved u b w := by
  unfold after
  rw [extend_back _ w h]

def centerRow (Y : I → MvPolynomial Ω L) (f : MvPolynomial I L) :=
  symbolic R D (aeval (noisy Y s) f)

theorem centerRow_bound (hn : 1 ≤ n)
    {Y : I → MvPolynomial Ω L} (hY : ∀ j i, degreeOf j (Y i) ≤ n)
    {B : ℕ} (f : MvPolynomial I L) (hf : f.totalDegree ≤ B) (e : Ω ⊕ I →₀ ℕ) :
    Bounded (n*B) (coeff e (centerRow R D s Y f)) := by
  apply symbolic_degree
  exact fun j => degree_at (noisy Y s) (noisy_degree Y s hn hY j) f hf

variable [Fintype Ω]

theorem centerRow_value (f : MvPolynomial (Rows A n ⊕ A) L) :
    MvPolynomial.map (eval (u.integer.subtype ∘ x))
      (centerRow R D s (samples A Finset.univ n b p) f) =
      aeval (noisy (samples A R n (after u D b x) p) s) f := by
  have he : sub (moveSub u R (extend D x)) ∘ samples A Finset.univ n b p =
      samples A R n (after u D b x) p :=
    move_tuple u A R _ n b p _ (Finset.subset_univ R) (fun i hi => (hi (Finset.mem_univ _)).elim)
  rw [centerRow,symbolic_specialize,← AlgHom.comp_apply,sub_aeval,noisy_sub,he]

variable [Fintype J] [DecidableEq J] {B : ℕ}
    (v : Basis J L (restrictTotalDegree (Rows A n ⊕ A) L B))
    (e : J → Ω ⊕ (Rows A n ⊕ A) →₀ ℕ)

def centerMinor : MvPolynomial D L :=
  (Matrix.of (fun i j : J => coeff (e j)
    (centerRow R D s (samples A Finset.univ n b p) (v i).val))).det

theorem centerMinor_bound (hn : 1 ≤ n) (hp : Bounded n p) :
    Bounded (Fintype.card J * (n*B)) (centerMinor A R D n b p s v e) := by
  intro i
  apply OpenTest.det_degree
  intro j k
  exact centerRow_bound R D n s hn (sample_degree A Finset.univ n b p hn hp) (v j).val
    ((mem_restrictTotalDegree _ _ _).mp (v j).property) (e k) i

theorem centerMinor_value :
    eval (u.integer.subtype ∘ x) (centerMinor A R D n b p s v e) =
      (minor (samples A R n (after u D b x) p) s
        ((restrictTotalDegree (Rows A n ⊕ A) L B).subtype ∘ v) e).det := by
  rw [centerMinor,RingHom.map_det]
  congr 1
  ext i j
  exact (coeff_map _ _ _).symm.trans
    (congrArg (coeff (e j)) (centerRow_value u A R D n b p s x (v i).val))

end WeightedCube.Carrier

end

/-!
# The reference Gauss chart as a concrete rational function field

The observed point has the actual free polynomial tuple as its center
and independent variables of scale s as its noise. Scalar tests evaluate
to the same elements as the noisy polynomials determining the score.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Vars

open MvPolynomial Weighted.Gauss Table Jet

variable {K Γ k : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} (r : Data u k) {U I : Type} (Y : I → MvPolynomial U K) (s : K)

def observed : Gauss I K (extVal r (U ⊕ I)).integer :=
  ((readOuter r U I).transpose (readInner r U I) (agree r U I)).gaussChart C Y s
    (order_compares _) ((readOuter r U I).transpose_orders _ (agree r U I)
      (joint_orders r U I) (inner_orders r U I))

theorem scalar : (observed r Y s).ι = const (U ⊕ I) := by
  apply RingHom.ext
  intro a
  change ((readOuter r U I).transpose (readInner r U I) (agree r U I)).scalar (C a) = _
  rw [Read.transposed_scalar,map_C]
  exact DFunLike.congr_fun (base r U I) a

theorem free_map (p : MvPolynomial U K) :
    (readOuter r U I).ψ (MvPolynomial.map C p) = incl _ (rename Sum.inl p) := by
  change joint U I _ = _
  apply congrArg (incl _)
  apply (sumAlgEquiv K U I).injective
  change sumAlgEquiv K U I ((sumAlgEquiv K U I).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl K U I) p).symm

theorem center (i : I) :
    (observed r Y s).b i = incl _ (rename Sum.inl (Y i)) := by
  change ((readOuter r U I).transpose (readInner r U I) (agree r U I)).scalar (Y i) = _
  rw [Read.transposed_scalar,free_map]

theorem observation (i : I) :
    (observed r Y s).y i = incl _ (Weighted.Gauss.noisy Y s i) := by
  let R := (readOuter r U I).transpose (readInner r U I) (agree r U I)
  have hx : R.ψ (X i) = incl _ (X (.inr i)) := by
    change joint U I (swap (X i)) = _
    rw [swap_X,joint_C,rename_X]
  have hb : R.ψ (C (Y i)) = incl _ (rename Sum.inl (Y i)) := center r Y s i
  have hs : R.ψ (C (C s)) = incl _ (C s) := DFunLike.congr_fun (scalar r Y s) s
  change R.ψ (C (Y i) + C (C s) * X i) = _
  rw [map_add,map_mul,hx,hb,hs,Weighted.Gauss.noisy,map_add,map_mul]

theorem observed_eval (p : MvPolynomial I K) :
    eval₂Hom (observed r Y s).ι (observed r Y s).y p =
      incl _ (aeval (Weighted.Gauss.noisy Y s) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C,scalar,aeval_C,MvPolynomial.algebraMap_eq]; rfl
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,eval₂Hom_X',aeval_X,observation]

theorem observed_norm (p : MvPolynomial I K) :
    extVal r _ (eval₂Hom (observed r Y s).ι (observed r Y s).y p) =
      norm u (aeval (Weighted.Gauss.noisy Y s) p) := by
  rw [observed_eval,map_incl]

theorem integral_test (p : MvPolynomial I K) :
    eval₂Hom (observed r Y s).ι (observed r Y s).y p ∈ (extVal r _).integer ↔
      norm u (aeval (Weighted.Gauss.noisy Y s) p) ≤ 1 := by
  rw [Valuation.mem_integer_iff,observed_norm]

theorem same_values : (observed r Y s).SameValues := by
  intro x hx
  obtain ⟨a,ha⟩ := value_scalar r (U ⊕ I) x
  refine ⟨a⁻¹,?_⟩
  rw [Read.unit_iff (order_compares _),scalar]
  change extVal r _ _ = extVal r _ 1
  have hn : u a ≠ 0 := ha ▸ ((extVal r _).pos_iff.mpr hx).ne'
  rw [map_mul,map_const,u.map_inv,ha,inv_mul_cancel₀ hn,map_one]

end WeightedCube.Vars

end

/-!
# Quantitative open conditions on a center move

A condition is certified by one nonzero polynomial in the residue of the
move. Its degree bound is per coordinate. Conditions compose by addition
of their bounds. The chosen points can use an arbitrary fixed lift of a
finite residue grid, so numerical selection does not require the actual
certifying polynomial as input.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {σ J L Γ k : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation L Γ} (r : Data u k) {a d : ℕ} {P Q : (σ → u.integer) → Prop}

def OpenMove (d : ℕ) (P : (σ → u.integer) → Prop) : Prop :=
  ∃ p : MvPolynomial σ k, p ≠ 0 ∧ Bounded d p ∧
    ∀ x, eval (r.red ∘ x) p ≠ 0 → P x

namespace OpenMove

variable {r}

theorem weaken (h : OpenMove r d P) (hPQ : ∀ x, P x → Q x) : OpenMove r d Q := by
  obtain ⟨p,hp,hd,h⟩ := h
  exact ⟨p,hp,hd,fun x hx => hPQ x (h _ hx)⟩

theorem larger (h : OpenMove r a P) (ha : a ≤ d) : OpenMove r d P := by
  obtain ⟨p,hp,hd,h⟩ := h
  exact ⟨p,hp,fun i => (hd i).trans ha,h⟩

theorem trivial (h : ∀ x, P x) : OpenMove r d P :=
  ⟨1,one_ne_zero,fun _ => by simp,fun x _ => h x⟩

theorem both (h : OpenMove r a P) (g : OpenMove r d Q) :
    OpenMove r (a+d) (fun x => P x ∧ Q x) := by
  obtain ⟨p,hp,hd,h⟩ := h
  obtain ⟨q,hq,he,g⟩ := g
  refine ⟨p*q,mul_ne_zero hp hq,fun i =>
    (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hd i) (he i)),?_⟩
  intro x hx
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨h x hx.1,g x hx.2⟩

theorem family (E : Finset J) (d : J → ℕ) (P : J → (σ → u.integer) → Prop)
    (h : ∀ j ∈ E, OpenMove r (d j) (P j)) :
    OpenMove r (∑ j ∈ E, d j) (fun x => ∀ j ∈ E, P j x) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact trivial (by simp)
  | @insert j E hj ih =>
    rw [Finset.sum_insert hj]
    have hE := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ((h j (Finset.mem_insert_self _ _)).both hE).weaken
      (by intro x hx i hi; rcases Finset.mem_insert.mp hi with rfl|hi; exact hx.1; exact hx.2 i hi)

theorem grid [Fintype σ] (h : OpenMove r d P) (Z : Finset k) (hz : d < Z.card)
    (lift : k → u.integer) (hl : Function.RightInverse lift r.red) :
    ∃ z : σ → k, (∀ i, z i ∈ Z) ∧ P (lift ∘ z) := by
  obtain ⟨p,hp,hd,h⟩ := h
  obtain ⟨z,hz,hne⟩ := GridSearch.finite_grid hp Z hz
    (fun _ hm i => (monomial_le_degreeOf i hm).trans (hd i))
  refine ⟨z,hz,h _ ?_⟩
  rw [show r.red ∘ (lift ∘ z) = z from funext (fun i => hl (z i))]
  exact hne

end OpenMove

theorem eval_le_norm (u : Valuation L Γ) (p : MvPolynomial σ L) (x : σ → u.integer) :
    u (eval (u.integer.subtype ∘ x) p) ≤ norm u p := by
  let δ := fun i => (C (x i) : MvPolynomial σ u.integer)
  have he : sub δ p = C (eval (u.integer.subtype ∘ x) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [sub_C,eval_C]
    | add p q h g => rw [map_add,map_add,map_add,h,g]
    | mul_X p i h =>
      rw [map_mul,h,sub_X,map_mul,map_mul,eval_X]
      simp [δ,inc]
  have h := sub_le δ p
  rw [he,norm_C] at h
  exact h

theorem open_value (p : MvPolynomial σ L) (hp : Bounded d p) :
    OpenMove r d (fun x => u (eval (u.integer.subtype ∘ x) p) = norm u p) := by
  by_cases hz : p = 0
  · subst p
    exact OpenMove.trivial (by simp)
  obtain ⟨c,hc,hunit⟩ := normalized u hz
  obtain ⟨q,hq⟩ := Weighted.Gauss.lift hunit.le
  have hdegree : Bounded d q := by
    intro i
    apply degreeOf_le_iff.mpr
    intro e he
    rw [← support_map_of_injective _ u.integer.subtype_injective,hq] at he
    exact (monomial_le_degreeOf _ he).trans ((degreeOf_C_mul_le _ _ _).trans (hp i))
  refine ⟨MvPolynomial.map r.red q,(red_nonzero r _).mpr (by rwa [hq]),hdegree.map _,?_⟩
  intro x hx
  rw [← map_eval,r.unit] at hx
  change u (u.integer.subtype (eval x q)) = 1 at hx
  rw [map_eval,hq,map_mul,eval_C,u.map_mul] at hx
  rw [norm_C_mul] at hunit
  exact mul_left_cancel₀ (u.pos_iff.mpr hc).ne' (hx.trans hunit.symm)

end WeightedCube.Carrier

end

/-!
# Simultaneous preservation of determinant scores

One optimal minor at a known move gives a nonzero residue polynomial
whose nonvanishing guarantees at least the same multiplicative score.
The known move can be zero, a sparse specialization or any other integral
choice. The degree bound is uniform in that choice.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

variable {Ω L Γ k J : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation L Γ} (r : Data u k)
    (A R D : Finset Ω) (n : ℕ) (b : Ω → L) (p : MvPolynomial Ω L) (s : L)
    [Fintype J] [DecidableEq J] {B : ℕ}
    (v : Basis J L (restrictTotalDegree (Rows A n ⊕ A) L B))

def chartScore (u : Valuation L Γ) :=
  measure u v (noisy (samples A R n b p) s)

variable [Fintype Ω] (hn : 1 ≤ n) (hp : Bounded n p) (hs : s ≠ 0)

include hn hp hs in
theorem score_open (y : D → u.integer) :
    OpenMove r (Fintype.card J * (n*B)) (fun x =>
      chartScore A R n (after u D b y) p s v u ≤
      chartScore A R n (after u D b x) p s v u) := by
  obtain ⟨e,_,he⟩ := attain_minor u v (samples A R n (after u D b y) p) hs
  let f := centerMinor A R D n b p s v e
  have hf : Bounded (Fintype.card J * (n*B)) f :=
    centerMinor_bound A R D n b p s v e hn hp
  apply (open_value r f hf).weaken
  intro x hx
  unfold chartScore
  rw [he,← centerMinor_value u A R D n b p s y v e]
  have hle := eval_le_norm u f y
  apply hle.trans
  rw [← hx]
  rw [centerMinor_value u A R D n b p s x v e]
  exact minor_le u v _ _ _

include hn hp hs in
theorem hold_open :
    OpenMove r (Fintype.card J * (n*B)) (fun x : D → u.integer =>
      chartScore A R n b p s v u ≤
      chartScore A R n (after u D b x) p s v u) := by
  have h := score_open r A R D n b p s v hn hp hs 0
  rwa [after_zero] at h

end WeightedCube.Carrier

end

/-!
# One observation in the numerical search

An observation records the tuple, the space of scalar tests and its
basis. Its free set can change. Its cost is the individual degree bound
for one open score condition.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

structure Observer (Ω L : Type) [Field L] (n : ℕ) where
  A : Finset Ω
  B : ℕ
  J : Type
  [rows : Fintype J]
  [dec : DecidableEq J]
  v : Basis J L (restrictTotalDegree (Rows A n ⊕ A) L B)

attribute [instance] Observer.rows Observer.dec

namespace Observer

variable {Ω L Γ k : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation L Γ} {n : ℕ} (a : Observer Ω L n)
    (r : Data u k) (R D : Finset Ω) (b : Ω → L) (p : MvPolynomial Ω L) (s : L)

def cost := Fintype.card a.J * (n*a.B)

def count := Fintype.card (Rows a.A n ⊕ a.A)

def large : Prop := Weighted.Chart.testDegree a.count n ≤ a.B

def score (u : Valuation L Γ) := chartScore a.A R n b p s a.v u

def scalar (u : Valuation L Γ) (f : MvPolynomial (Rows a.A n ⊕ a.A) L) :=
  norm u (aeval (noisy (samples a.A R n b p) s) f)

variable [Fintype Ω] (hn : 1 ≤ n) (hp : Bounded n p) (hs : s ≠ 0)

include hn hp hs in
theorem hold :
    OpenMove r a.cost (fun x : D → u.integer =>
      a.score R b p s u ≤ a.score R (after u D b x) p s u) :=
  hold_open r a.A R D n b p s a.v hn hp hs

include hn hp hs in
theorem attain [Infinite k] :
    ∃ R ⊆ D, R.card ≤ a.count ∧
      OpenMove r a.cost (fun x : D → u.integer =>
        a.score D b p s u ≤ a.score R (after u D b x) p s u) := by
  obtain ⟨R,hR,hc,w,hw,he,_⟩ := sparse_move u a.A D n b p r a.v hs
  have h := score_open r a.A R D n b p s a.v hn hp hs (w ∘ Subtype.val)
  rw [after_back u D b w hw] at h
  refine ⟨R,hR,hc,h.weaken ?_⟩
  intro x hx
  exact he.le.trans hx

include r hn hp hs in
theorem stable (h : a.large) (x : D → u.integer)
    (hstop : a.score (R ∪ D) b p s u ≤ a.score R b p s u)
    (hkeep : a.score R b p s u ≤ a.score R (after u D b x) p s u) :
    ∀ t : L, u s ≤ u t → ∀ f, a.scalar R (after u D b x) p t u f = a.scalar R b p t u f :=
  phase_two_move u a.A R (R ∪ D) n b p (extend D x) r a.v hn hp h hs Finset.subset_union_left
    (fun i hi => extend_out D x i (fun hd => hi (Finset.mem_union_right R hd))) hstop hkeep

end Observer

end WeightedCube.Carrier

end

/-!
# The simultaneous numerical step

One grid works for any finite family of observations, with independent
test degrees and free sets, together with additional open conditions.
The multiplicative score increases in a successful phase-one move.
At a terminal family of free sets, every accepted phase-two move
preserves all scalar tests for every member of the family.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Module Weighted.Gauss Table

variable {Ω L Γ k α : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] [Fintype Ω] [Fintype α] {u : Valuation L Γ} {n : ℕ}
    (r : Data u k) (a : α → Observer Ω L n) (R : α → Finset Ω)
    (D : Finset Ω) (b : Ω → L) (p : MvPolynomial Ω L) (s : L)
    (hn : 1 ≤ n) (hp : Bounded n p) (hs : s ≠ 0)

def cost := ∑ j, (a j).cost

def Keeps (c : Ω → L) (u : Valuation L Γ) : Prop :=
  ∀ j, (a j).score (R j) b p s u ≤ (a j).score (R j) c p s u

def Stable (c : Ω → L) (u : Valuation L Γ) : Prop :=
  ∀ j t, u s ≤ u t → ∀ f, (a j).scalar (R j) c p t u f = (a j).scalar (R j) b p t u f

def Stopped (u : Valuation L Γ) : Prop :=
  ∀ j, (a j).score (R j ∪ D) b p s u ≤ (a j).score (R j) b p s u

include hn hp hs in
theorem preserves :
    OpenMove r (cost a) (fun x : D → u.integer => Keeps a R b p s (after u D b x) u) := by
  have h := OpenMove.family Finset.univ (fun j => (a j).cost)
    (fun j (x : D → u.integer) =>
      (a j).score (R j) b p s u ≤ (a j).score (R j) (after u D b x) p s u)
    (fun j _ => (a j).hold r (R j) D b p s hn hp hs)
  exact h.weaken (fun _ hx j => hx j (Finset.mem_univ _))

variable {d : ℕ} (Z : Finset k) (lift : k → u.integer)
    (hl : Function.RightInverse lift r.red)

include hn hp hs hl in
theorem phase_one_grid [Infinite k] (j : α)
    {P : (D → u.integer) → Prop} (hP : OpenMove r d P)
    (hz : cost a + (a j).cost + d < Z.card) :
    ∃ E ⊆ D, E.card ≤ (a j).count ∧ ∃ z : D → k, (∀ i, z i ∈ Z) ∧
      P (lift ∘ z) ∧ Keeps a R b p s (after u D b (lift ∘ z)) u ∧
      (a j).score D b p s u ≤ (a j).score E (after u D b (lift ∘ z)) p s u := by
  obtain ⟨E,hE,hc,h⟩ := (a j).attain r D b p s hn hp hs
  have g := ((preserves r a R D b p s hn hp hs).both h).both hP
  obtain ⟨z,hz,⟨hk,he⟩,hP⟩ := g.grid Z hz lift hl
  exact ⟨E,hE,hc,z,hz,hP,hk,he⟩

include hn hp hs hl in
theorem phase_two_grid (hlarge : ∀ j, (a j).large) (hstop : Stopped a R D b p s u)
    {P : (D → u.integer) → Prop} (hP : OpenMove r d P)
    (hz : cost a + d < Z.card) :
    ∃ z : D → k, (∀ i, z i ∈ Z) ∧ P (lift ∘ z) ∧
      Keeps a R b p s (after u D b (lift ∘ z)) u ∧
      Stable a R b p s (after u D b (lift ∘ z)) u := by
  have g := (preserves r a R D b p s hn hp hs).both hP
  obtain ⟨z,hz,hk,hP⟩ := g.grid Z hz lift hl
  exact ⟨z,hz,hP,hk,fun j => (a j).stable r (R j) D b p s hn hp hs
    (hlarge j) _ (hstop j) (hk j)⟩

end WeightedCube.Carrier

end

/-!
# Merging a free chart and an independent center movement

A label belonging to both sets has two displacement variables before
specialization. Sending one of them to zero recovers the ordinary chart
on the union. Consequently some coefficient of the symbolic chart has
Gauss value at least the value on the union.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ I H : Type} [Field L] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (R D : Finset Ω)

def joinVars : (Ω ⊕ I) ⊕ D → MvPolynomial (Ω ⊕ I) u.integer :=
  Sum.elim X fun i => if i.val ∈ R then 0 else X (.inl i.val)

theorem merge (q : MvPolynomial (Ω ⊕ I) L) :
    sub (joinVars u R D) ((sumAlgEquiv L (Ω ⊕ I) D).symm (symbolic R D q)) =
    sub (keep I (limit u (R ∪ D))) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [symbolic,Table.joint,localize]
  | add q z hq hz => rw [map_add,map_add,map_add,hq,hz,map_add]
  | mul_X q i hq =>
    rw [map_mul,map_mul,map_mul,hq,map_mul,sub_X]
    congr 1
    cases i with
    | inl i =>
      by_cases hi : i ∈ R <;> by_cases hd : i ∈ D <;>
        simp [symbolic,Table.joint,localize,point,fill,moving,held,label,hd,hi,
          sub_X,inc,keep,joinVars,limit]
    | inr j => simp [symbolic,Table.joint,localize,point,fill,moving,held,sub_X,inc,keep,joinVars]

theorem outer_attains (q : MvPolynomial H (MvPolynomial I L)) :
    ∃ e, norm u ((sumAlgEquiv L H I).symm q) ≤ norm u (coeff e q) := by
  classical
  by_cases hz : q = 0
  · subst q
    exact ⟨0,by simp⟩
  obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_sup q.support (support_nonempty.mpr hz)
    (fun d => norm u (coeff d q))
  refine ⟨e,?_⟩
  obtain ⟨d,hd⟩ := attains u (coeff e q)
  rw [hd,split_le,AlgEquiv.apply_symm_apply,← hd,← he]
  intro a
  by_cases ha : a ∈ q.support
  · exact Finset.le_sup (f := fun d => norm u (coeff d q)) ha
  · rw [notMem_support_iff.mp ha,norm_zero]
    exact zero_le'

theorem symbolic_attains (q : MvPolynomial (Ω ⊕ I) L) :
    ∃ e, norm u (sub (keep I (limit u (R ∪ D))) q) ≤ norm u (coeff e (symbolic R D q)) := by
  obtain ⟨e,he⟩ := outer_attains u (symbolic R D q)
  rw [← merge]
  exact ⟨e,(sub_le _ _).trans he⟩

end WeightedCube.Carrier

end

/-!
# Open threshold conditions with independent auxiliary variables

The polynomial q depends on center labels and arbitrary independent
auxiliary variables. At the numerical point all auxiliary variables
remain free. The theorem below turns a generic threshold on R ∪ D
into a numerical move on D, leaving R free. Neither the threshold nor
the coefficients need be units.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ k I : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] (u : Valuation L Γ) (R S D : Finset Ω)
    (b : Ω → L) (q : MvPolynomial (Ω ⊕ I) L)

def atChart : MvPolynomial (Ω ⊕ I) L →+* MvPolynomial (Ω ⊕ I) L :=
  localize (held R) (Sum.elim b 0)

theorem held_distinct : Distinct (held (I := I) R) := by
  have h (i j : Ω ⊕ I) (he : held R i = some j) : i = j := by
    cases i with
    | inl i =>
      by_cases hr : i ∈ R <;> simp [held,hr] at he
      exact he
    | inr i => simpa [held] using he
  exact fun _ _ _ hi hj => (h _ _ hi).trans (h _ _ hj).symm

theorem chart_degree {d : ℕ} (h : Bounded d q) : Bounded d (atChart R b q) :=
  h.local _ (held_distinct _) _

theorem hold_chart (hin : R ⊆ S) :
    sub (keep I (limit u R)) (atChart S b q) = atChart R b q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [atChart,localize]
  | add q z hq hz => rw [map_add,map_add,hq,hz,map_add]
  | mul_X q i hq =>
    rw [map_mul,map_mul,hq,map_mul]
    congr 1
    cases i with
    | inl i =>
      by_cases hi : i ∈ R
      · simp [atChart,localize,point,held,fill,hi,hin hi,sub_X,inc,keep,limit]
      · by_cases h : i ∈ S <;> simp [atChart,localize,point,held,fill,hi,h,sub_X,inc,keep,limit]
    | inr j => simp [atChart,localize,point,held,fill,sub_X,inc,keep]

theorem chart_mono (hin : R ⊆ S) : norm u (atChart R b q) ≤ norm u (atChart S b q) := by
  rw [← hold_chart u R S b q hin]
  exact sub_le _ _

variable [Fintype Ω]

theorem move_chart (x : D → u.integer) :
    sub (keep I (moveSub u R (extend D x))) (atChart Finset.univ b q) =
      atChart R (after u D b x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [atChart,localize]
  | add q z hq hz => rw [map_add,map_add,hq,hz,map_add]
  | mul_X q i hq =>
    rw [map_mul,map_mul,hq,map_mul]
    congr 1
    cases i with
    | inl i =>
      by_cases hr : i ∈ R <;>
        simp [atChart,localize,point,held,fill,hr,sub_X,inc,keep,moveSub,limit,
          after,moved,add_assoc]
    | inr j => simp [atChart,localize,point,held,fill,sub_X,inc,keep]

variable {u} (r : Data u k)

theorem condition_open {d : ℕ} (hd : Bounded d q) :
    OpenMove r d (fun x : D → u.integer =>
      norm u (atChart (R ∪ D) b q) ≤ norm u (atChart R (after u D b x) q)) := by
  let z := atChart Finset.univ b q
  obtain ⟨e,he⟩ := symbolic_attains u R D z
  have h : Bounded d z := chart_degree _ b q hd
  apply (open_value r _ (symbolic_degree R D d h e)).weaken
  intro x hx
  have hs : MvPolynomial.map (eval (u.integer.subtype ∘ x)) (symbolic R D z) =
      atChart R (after u D b x) q :=
    (symbolic_specialize u R D x z).trans (move_chart u R D b q x)
  have he' : norm u (atChart (R ∪ D) b q) ≤ norm u (coeff e (symbolic R D z)) := by
    rw [← hold_chart u (R ∪ D) _ b q (Finset.subset_univ _)]
    exact he
  exact he'.trans (hx.ge.trans (by rw [← coeff_map, hs]; exact coeff_le u _ _))

end WeightedCube.Carrier

end

/-!
# A finite family of numerical conditions

A requirement is a lower bound for the multiplicative Gauss value of a
polynomial on a center and auxiliary indeterminates. Each requirement
comes with the set of labels on which the bound is initially known.
It is enough to move on the assigned set of a single unmet requirement.
Every previously met requirement stays met, and all others retain their
generic bound. A condition with empty assigned set is kept throughout.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table
open scoped Classical

structure Request (Ω L Γ : Type) [Field L] where
  I : Type
  q : MvPolynomial (Ω ⊕ I) L
  d : ℕ
  hq : Bounded d q
  threshold : Γ
  assigned : Finset Ω

namespace Request

variable {Ω L Γ k : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation L Γ} (w : Request Ω L Γ)
    (r : Data u k) (b : Ω → L) (D R S : Finset Ω)

def holds (u : Valuation L Γ) : Prop := w.threshold ≤ norm u (atChart R b w.q)

def met (u : Valuation L Γ) : Prop := w.holds b ∅ u

def feasible (u : Valuation L Γ) : Prop := w.holds b w.assigned u

theorem larger (h : R ⊆ S) (hR : w.holds b R u) : w.holds b S u :=
  hR.trans (chart_mono u R S b w.q h)

variable [Fintype Ω]

theorem achievable (h : w.holds b (R ∪ D) u) :
    OpenMove r w.d (fun x : D → u.integer => w.holds (after u D b x) R u) :=
  (condition_open R D b w.q r w.hq).weaken fun _ he => h.trans he

theorem maintain (h : w.met b u) :
    OpenMove r w.d (fun x : D → u.integer => w.met (after u D b x) u) :=
  w.achievable r b D ∅ (w.larger b ∅ _ (Finset.empty_subset _) h)

theorem realize (h : w.feasible b u) :
    OpenMove r w.d (fun x : w.assigned → u.integer => w.met (after u w.assigned b x) u) :=
  w.achievable r b w.assigned ∅ (by simpa [feasible] using h)

end Request

variable {Ω L Γ k β : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation L Γ} (r : Data u k)
    (W : β → Request Ω L Γ) (b : Ω → L)

def Satisfied (u : Valuation L Γ) : Prop := ∀ i, (W i).met b u

variable [Fintype Ω] [Fintype β]

def fees := ∑ i, (W i).d

theorem all_maintain (D : Finset Ω) (h : Satisfied W b u) :
    OpenMove r (fees W) (fun x : D → u.integer => Satisfied W (after u D b x) u) := by
  have g := OpenMove.family Finset.univ (fun i => (W i).d)
    (fun i (x : D → u.integer) => (W i).met (after u D b x) u)
    (fun i _ => (W i).maintain r b D (h i))
  exact g.weaken fun _ hx i => hx i (Finset.mem_univ _)

end WeightedCube.Carrier

end
