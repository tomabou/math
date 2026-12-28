import WeightedEdmonds.Cube.Budget

/-!
# Replacing a single column of a mixed minor

The cofactor test is used only in the proof of existence of a good sparse move.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Module Weighted.Gauss

variable {K Γ I J U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype J] [DecidableEq J]

def columnMap (M : Matrix J J K) (j : J) : (J → K) →ₗ[K] K where
  toFun v := (M.updateCol j v).det
  map_add' := M.det_updateCol_add j
  map_smul' := M.det_updateCol_smul j

theorem column_sum (M : Matrix J J K) (j : J) (v : J → K) :
    (M.updateCol j v).det = ∑ i, columnMap M j (Pi.basisFun K J i) * v i := by
  have h := congrArg (columnMap M j) ((Pi.basisFun K J).sum_repr v)
  rw [map_sum] at h
  simp only [map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  exact h.symm.trans (Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _))

variable {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)

def replacement (M : Matrix J J K) (j : J) : L :=
  testRow b (fun i ↦ columnMap M j (Pi.basisFun K J i))

def mixed (Y : J → I → MvPolynomial U K) (e : J → U →₀ ℕ) :
    Matrix J J K :=
  Matrix.of fun i j ↦ coeff (e j) (values b (Y j) i)

theorem replace_column (Y : J → I → MvPolynomial U K) (e : J → U →₀ ℕ)
    (j : J) (Y' : J → I → MvPolynomial U K) (hY : ∀ i, i ≠ j → Y' i = Y i)
    (c : U →₀ ℕ) :
    (mixed b Y' (Function.update e j c)).det =
      coeff c (aeval (Y' j) (replacement b (mixed b Y e) j).val) := by
  let v := fun i ↦ coeff c (values b (Y' j) i)
  have heq : mixed b Y' (Function.update e j c) = (mixed b Y e).updateCol j v := by
    ext i l
    rw [Matrix.updateCol_apply]
    by_cases hl : l = j
    · subst l
      simp [mixed,v]
    · simp [mixed,hY l hl,hl]
  rw [heq,column_sum,replacement,testRow_coeff]

theorem replacement_ge (u : Valuation K Γ)
    (Y : J → I → MvPolynomial U K) (e : J → U →₀ ℕ) (j : J) :
    u (mixed b Y e).det ≤ norm u (aeval (Y j) (replacement b (mixed b Y e) j).val) := by
  have hm := replace_column b Y e j Y (fun _ _ ↦ rfl) (e j)
  rw [Function.update_eq_self] at hm
  exact (congrArg u hm).le.trans (coeff_le u _ _)

theorem reachable (u : Valuation K Γ) {v : Γ}
    (Y : J → I → MvPolynomial U K) (e : J → U →₀ ℕ)
    (j : J) (Y' : J → I → MvPolynomial U K) (hY : ∀ i, i ≠ j → Y' i = Y i)
    (h : v ≤ norm u (aeval (Y' j) (replacement b (mixed b Y e) j).val)) :
    ∃ e' : J → U →₀ ℕ, v ≤ u (mixed b Y' e').det := by
  obtain ⟨c,hc⟩ := attains u (aeval (Y' j) (replacement b (mixed b Y e) j).val)
  refine ⟨Function.update e j c,?_⟩
  rw [replace_column b Y e j Y' hY c]
  exact h.trans hc.le

end ValueSearch

end

/-!
# Evaluation columns and coefficient columns

For a full minor, the only information needed from one column is the
largest achievable value on each linear combination of rows. This makes
finite grid evaluations interchangeable with coefficient extraction.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Module Weighted.Gauss

variable {K Γ I J U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype J] [DecidableEq J] {L : Submodule K (MvPolynomial I K)}
    (u : Valuation K Γ) (b : Basis J K L)

abbrev Form (K : Type) [Field K] {I : Type} (L : Submodule K (MvPolynomial I K)) :=
  L →ₗ[K] K

def read (b : Basis J K L) (f : J → Form K L) : Matrix J J K :=
  Matrix.of fun i j ↦ f j (b i)

def Reaches (A : J → Set (Form K L)) (g : Γ) : Prop :=
  ∃ f : J → Form K L, (∀ j, f j ∈ A j) ∧ g ≤ u (read b f).det

theorem exchange (f : J → Form K L) (j : J) (q : Form K L) :
    (read b (Function.update f j q)).det = q (replacement b (read b f) j) := by
  have he : read b (Function.update f j q) = (read b f).updateCol j (q ∘ b) := by
    ext i l
    by_cases hl : l = j
    · subst l; simp [read]
    · simp [read,hl]
  rw [he,column_sum,replacement,testRow,map_sum]
  simp only [map_smul,smul_eq_mul,Function.comp_apply]

theorem read_eq (f : J → Form K L) (j : J) :
    (read b f).det = f j (replacement b (read b f) j) := by
  simpa only [Function.update_eq_self] using exchange b f j (f j)

theorem reaches_mono (A B : J → Set (Form K L)) (g : Γ)
    (h : ∀ j, ∀ f ∈ A j, ∀ p, ∃ q ∈ B j, u (f p) ≤ u (q p))
    (ha : Reaches u b A g) : Reaches u b B g := by
  have hence (F : Finset J) :
      Reaches u b (fun i ↦ if i ∈ F then B i else A i) g := by
    induction F using Finset.induction_on with
    | empty => simpa using ha
    | @insert j F hj ih =>
      obtain ⟨f,hf,he⟩ := ih
      obtain ⟨q,hq,hv⟩ := h j (f j) (by simpa [hj] using hf j)
        (replacement b (read b f) j)
      refine ⟨Function.update f j q,?_,?_⟩
      · intro i
        by_cases hi : i = j
        · subst i; simpa using hq
        · simpa [hi] using hf i
      · rw [exchange]
        exact he.trans ((congrArg u (read_eq b f j)).le.trans hv)
  simpa using hence Finset.univ

def spectral (L : Submodule K (MvPolynomial I K)) (η : I → MvPolynomial U K)
    (e : U →₀ ℕ) : Form K L :=
  (lcoeff K e).comp ((aeval η).toLinearMap.comp L.subtype)

def inspect (L : Submodule K (MvPolynomial I K)) (η : I → K) : Form K L :=
  (aeval η).toLinearMap.comp L.subtype

theorem read_cols {V : J → Type} (A : (j : J) → V j → Form K L) (g : Γ) :
    Reaches u b (fun j ↦ Set.range (A j)) g ↔
      ∃ c : (j : J) → V j, g ≤ u (read b (fun j ↦ A j (c j))).det := by
  constructor
  · rintro ⟨f,hf,he⟩
    choose c hc using hf
    refine ⟨c,?_⟩
    rwa [show (fun j ↦ A j (c j)) = f from funext hc]
  · rintro ⟨c,he⟩
    exact ⟨_,fun j ↦ ⟨c j,rfl⟩,he⟩

theorem reaches_coeff (Y : J → I → MvPolynomial U K) (g : Γ) :
    Reaches u b (fun j ↦ Set.range (spectral L (Y j))) g ↔
      ∃ e, g ≤ u (mixed b Y e).det := read_cols u b (fun j ↦ spectral L (Y j)) g

theorem inspect_eval (v : U → K) (Y : I → MvPolynomial U K)
    (f : MvPolynomial I K) :
    aeval ((eval v) ∘ Y) f = eval v (aeval Y f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,map_mul,hf,aeval_X,aeval_X]; rfl

theorem reaches_iff {V : J → Type} (A : (j : J) → V j → I → K)
    (Y : J → I → MvPolynomial U K) (g : Γ)
    (hun : ∀ j, ∀ f : L, ∀ w : V j,
      u (aeval (A j w) f.val) ≤ norm u (aeval (Y j) f.val))
    (hex : ∀ j, ∀ f : L, ∃ w : V j,
      norm u (aeval (Y j) f.val) ≤ u (aeval (A j w) f.val)) :
    (∃ e, g ≤ u (mixed b Y e).det) ↔
    ∃ c : (j : J) → V j, g ≤ u (read b (fun j ↦ inspect L (A j (c j)))).det := by
  rw [← reaches_coeff,← read_cols u b (fun j w ↦ inspect L (A j w))]
  constructor
  · apply reaches_mono
    rintro j _ ⟨e,rfl⟩ f
    obtain ⟨w,hw⟩ := hex j f
    exact ⟨_,⟨w,rfl⟩,(coeff_le u (aeval (Y j) f.val) e).trans hw⟩
  · apply reaches_mono
    rintro j _ ⟨w,rfl⟩ f
    obtain ⟨e,he⟩ := attains u (aeval (Y j) f.val)
    exact ⟨_,⟨e,rfl⟩,(hun j f w).trans he.le⟩

end ValueSearch

end

/-!
# A full mixed minor realizes every bounded test

Different columns may use different centers. Their maximum recovers every
bounded test at the working precision and all coarser precisions.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Module Weighted.Gauss WeightedCube.Minor WeightedCube.Jet
open scoped Classical

variable {K Γ I J U : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype J] [DecidableEq J] (u : Valuation K Γ)
    {L : Submodule K (MvPolynomial I K)} (b : Basis J K L)
    (Y : I → MvPolynomial U K) (Z : J → I → MvPolynomial U K)

omit [DecidableEq J] in
theorem mixed_bound (e : J → U →₀ ℕ) (a : J → K) (j : J) :
    u ((a ᵥ* mixed b Z e) j) ≤ norm u (aeval (Z j) (testRow b a).val) := by
  have hh := coeff_le u (aeval (Z j) (testRow b a).val) (e j)
  rw [testRow_coeff] at hh
  exact hh

omit [DecidableEq J] in
theorem mixed_dominates (h : ∀ j f, f ∈ L →
    norm u (aeval (Z j) f) ≤ norm u (aeval Y f)) (e : J → U →₀ ℕ) :
    Dominates u (matrix b Y) (mixed b Z e) := by
  intro a c ha j
  exact (mixed_bound u b Z e a j).trans ((h j _ (testRow b a).property).trans
    ((testRow_le u b Y a c).mpr ha))

theorem mixed_le (hi : AlgebraicIndependent K Y)
    (h : ∀ j f, f ∈ L → norm u (aeval (Z j) f) ≤ norm u (aeval Y f))
    (e : J → U →₀ ℕ) (hm : measure u b Y ≤ u (mixed b Z e).det)
    (f : MvPolynomial I K) (hf : f ∈ L) (c : K)
    (hc : ∀ j, norm u (aeval (Z j) f) ≤ u c) :
    norm u (aeval Y f) ≤ u c := by
  let M := mixed b Z e
  have dom := mixed_dominates u b Y Z h e
  have nz : M.det ≠ 0 := u.pos_iff.mp ((measure_pos u b Y hi).trans_le hm)
  have hm' : u M.det ≤ score u M :=
    Finset.le_sup (f := fun p ↦ u (cols M p).det) (Finset.mem_univ id)
  have hin := matrix_indep b Y hi
  have eq := le_antisymm (hm.trans hm') (score_le u _ _ hin dom)
  have back := reverse_of_score u _ M hin (linearIndependent_rows_of_det_ne_zero nz) dom eq
  let p := (⟨f,hf⟩ : L)
  let a := fun i ↦ b.repr p i
  have he : (testRow b a).val = f := congrArg Subtype.val (b.sum_repr p)
  rw [← he,testRow_le]
  apply back
  intro j
  have h₀ := mixed_bound u b Z e a j
  rw [he] at h₀
  exact h₀.trans (hc j)

variable {d : ℕ}

theorem mixed_coarser (b : Basis J K (restrictTotalDegree I K d))
    {s t : K} (hs : s ≠ 0) (ht : u s ≤ u t)
    (h : ∀ j (f : MvPolynomial I K), norm u (aeval (noisy (Z j) s) f) ≤ norm u (aeval (noisy Y s) f))
    (hm : ∃ e, measure u b (noisy Y s) ≤ u (mixed b (fun j ↦ noisy (Z j) s) e).det)
    (f : MvPolynomial I K) (hf : f.totalDegree ≤ d)
    (c : K) (hc : ∀ j, norm u (aeval (noisy (Z j) t) f) ≤ u c) :
    norm u (aeval (noisy Y t) f) ≤ u c := by
  obtain ⟨e,he⟩ := hm
  rw [levels Y ht]
  intro a
  exact mixed_le u b _ _ (independent_noise Y hs) (fun j p _ ↦ h j p) e he _
    ((mem_restrictTotalDegree _ _ _).mpr ((taylor_degree _ _ _).trans hf)) _
    (fun j ↦ (levels (Z j) ht f c).mp (hc j) a)

theorem mixed_pick [Nonempty J] (b : Basis J K (restrictTotalDegree I K d))
    {s t : K} (hs : s ≠ 0) (ht : u s ≤ u t)
    (h : ∀ j (f : MvPolynomial I K), norm u (aeval (noisy (Z j) s) f) ≤ norm u (aeval (noisy Y s) f))
    (hm : ∃ e, measure u b (noisy Y s) ≤ u (mixed b (fun j ↦ noisy (Z j) s) e).det)
    (f : MvPolynomial I K) (hf : f.totalDegree ≤ d) :
    ∃ j, norm u (aeval (noisy Y t) f) ≤ norm u (aeval (noisy (Z j) t) f) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ norm u (aeval (noisy (Z i) t) f)) Finset.univ_nonempty
  obtain ⟨e,he⟩ := attains u (aeval (noisy (Z j) t) f)
  refine ⟨j,?_⟩
  rw [he]
  exact mixed_coarser u Y Z b hs ht h hm f hf _ fun i ↦ (hj i (Finset.mem_univ _)).trans he.le

end ValueSearch

end

/-!
# Finite evaluations at a sparse chart

One evaluation shifts only the current free coordinates and adds independent
noise to the raw and coefficient rows. The grid has nD+1 nodes, regardless
of the number of ambient labels and of the precision.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier WeightedCube.Table
open scoped Classical

variable {K k Γ Ω : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation K Γ} {n B g : ℕ}
    (A R : Finset Ω) (b : Ω → K) (p : MvPolynomial Ω K) (s : K)

def shift (R : Finset Ω) (b z : Ω → K) (i : Ω) := b i + if i ∈ R then z i else 0

theorem eval_samples (z : Ω → K) :
    eval z ∘ samples A R n b p = data A n (shift R b z) p := by
  rw [map_samples]
  have he : eval z ∘ point (active R) b = shift R b z := by
    funext i
    by_cases h : i ∈ R <;> simp [active_point,h,shift]
  rw [he]
  have hh : (eval z).comp C = RingHom.id K := RingHom.ext (fun a ↦ eval_C ..)
  rw [hh,map_id]

theorem eval_noisy (z : Ω ⊕ (Rows A n ⊕ A) → K) :
    eval z ∘ noisy (samples A R n b p) s =
    fun i ↦ data A n (shift R b (z ∘ Sum.inl)) p i + s * z (.inr i) := by
  funext i
  rw [Function.comp_apply,noisy,map_add,map_mul,eval_X,eval_C,eval_rename]
  exact congrArg (fun v ↦ v + s * z (.inr i))
    (congrFun (eval_samples (n := n) A R b p (z ∘ Sum.inl)) i)

abbrev Site (A R : Finset Ω) (n g : ℕ) :=
  (↥R → Fin g) × (Rows A n ⊕ A → Fin g)

variable (lift : k → u.integer) (node : Fin g → k)

def nodeValue (i : Fin g) : K := lift (node i)

def look (v : Site A R n g) (i : Rows A n ⊕ A) : K :=
  data A n (after u R b (lift ∘ node ∘ v.1)) p i + s*nodeValue lift node (v.2 i)

omit [Field k] in
theorem look_eq (v : Site A R n g) (z : Ω ⊕ (Rows A n ⊕ A) → K)
    (hz : ∀ i : R, z (.inl i.val) = nodeValue lift node (v.1 i))
    (he : ∀ i, z (.inr i) = nodeValue lift node (v.2 i)) :
    eval z ∘ noisy (samples A R n b p) s = look A R b p s lift node v := by
  rw [eval_noisy]
  have hb : shift R b (z ∘ Sum.inl) = after u R b (lift ∘ node ∘ v.1) := by
    funext i
    by_cases hi : i ∈ R
    · simp only [shift,if_pos hi,Function.comp_apply,hz ⟨i,hi⟩,after,moved,extend,dif_pos hi]
      rfl
    · simp [shift,after,moved,extend,hi]
  rw [hb]
  funext i
  rw [he,look]

omit [Field k] in
theorem look_le (v : Site A R n g) (f : MvPolynomial (Rows A n ⊕ A) K) :
    u (aeval (look A R b p s lift node v) f) ≤
    norm u (aeval (noisy (samples A R n b p) s) f) := by
  let z := Sum.elim (extend R (lift ∘ node ∘ v.1)) (lift ∘ node ∘ v.2)
  rw [← look_eq A R b p s lift node v (u.integer.subtype ∘ z)
    (by intro i; simp [z,extend,nodeValue]) (fun _ ↦ rfl),inspect_eval]
  exact eval_le_norm u _ z

variable [Fintype Ω] (r : Data u k)

theorem look_attains (hl : Function.RightInverse lift r.red) (hnod : Function.Injective node)
    (hn : 1 ≤ n) (hp : Bounded n p) (hsize : n*B < g)
    (f : MvPolynomial (Rows A n ⊕ A) K) (hf : f.totalDegree ≤ B) :
    ∃ v : Site A R n g, norm u (aeval (noisy (samples A R n b p) s) f) ≤
      u (aeval (look A R b p s lift node v) f) := by
  let Z := Finset.univ.image node
  have hZ : n*B < Z.card := by
    rw [show Z.card = g by simp [Z,Finset.card_image_of_injective _ hnod]]
    exact hsize
  obtain ⟨z,hz,h⟩ := (open_value r (aeval (noisy (samples A R n b p) s) f)
    (fun j ↦ degree_at _ (noisy_degree _ _ hn (sample_degree A R n b p hn hp) j) f hf)).grid
      Z hZ lift hl
  have hv : ∀ i, ∃ v, node v = z i := by
    intro i
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (hz i)
    exact ⟨v,hv⟩
  choose v hv using hv
  refine ⟨(fun i ↦ v (.inl i.val),fun i ↦ v (.inr i)),?_⟩
  rw [← look_eq A R b p s lift node _ (u.integer.subtype ∘ (lift ∘ z))
    (by intro i; simp [nodeValue,hv]) (by intro i; simp [nodeValue,hv]),inspect_eval]
  exact h.ge

end ValueSearch

end
