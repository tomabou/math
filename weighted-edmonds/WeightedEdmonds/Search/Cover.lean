import WeightedEdmonds.Cube.Subtables
import WeightedEdmonds.Search.Charts

/-!
# Partial mixed minors

For a fixed observer use one injection of its column slots into an array
of numerical centers. A mask selects the slots already read at their
numerical centers. The other slots are still read on the frozen chart.
Only one numerical center is changed by a move.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Module Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation K Γ} {n N : ℕ}
    (a : Observer Ω K n) (R : Finset Ω) (b : Ω → K) (p : MvPolynomial Ω K) (s : K)

abbrev Pool (Ω K : Type) (N : ℕ) := Fin N → Ω → K

abbrev Mask (a : Observer Ω K n) (N : ℕ) := (a.J ↪ Fin N) × Finset a.J

def chooseRows (y : Pool Ω K N) (σ : a.J ↪ Fin N) (F : Finset a.J) (i : a.J) :=
  if i ∈ F then noisy (samples a.A ∅ n (y (σ i)) p) s
  else noisy (samples a.A R n b p) s

def Met (u : Valuation K Γ) (y : Pool Ω K N) (σ : a.J ↪ Fin N) (F : Finset a.J) : Prop :=
  ∃ e, a.score R b p s u ≤ u (mixed a.v (chooseRows a R b p s y σ F) e).det

variable (r : Data u k) (y : Pool Ω K N) (σ : a.J ↪ Fin N) (F : Finset a.J)

theorem met_empty (u : Valuation K Γ) (hs : s ≠ 0) :
    Met a R b p s u y σ ∅ := by
  obtain ⟨e,_,he⟩ := attain_minor u a.v (samples a.A R n b p) hs
  refine ⟨e,?_⟩
  have h : chooseRows a R b p s y σ ∅ = fun _ ↦ noisy (samples a.A R n b p) s := by
    funext i
    simp [chooseRows]
  rw [h]
  exact he.le

variable [Fintype Ω] (hn : 1 ≤ n) (hp : WeightedCube.Table.Bounded n p)

def revise (u : Valuation K Γ) (D : Finset Ω) (y : Pool Ω K N)
    (i : Fin N) (w : D → u.integer) :=
  Function.update y i (after u D (y i) w)

omit [Fintype Ω] in
theorem revise_active (D : Finset Ω) (y : Pool Ω K N) (i : Fin N) (w : D → u.integer) :
    revise u D y i w i = after u D (y i) w := Function.update_self _ _ _

omit [Fintype Ω] in
theorem revise_idle (D : Finset Ω) (y : Pool Ω K N) (i j : Fin N)
    (h : j ≠ i) (w : D → u.integer) :
    revise u D y i w j = y j := Function.update_of_ne h _ _

include hn hp in
theorem column_open (D : Finset Ω) (G : Finset a.J) (j : a.J) (hj : j ∈ G)
    (hi : ∀ i, i ≠ j → (i ∈ G ↔ i ∈ F))
    (he : Met a R b p s u y σ F)
    (hm : ∀ f : MvPolynomial (Rows a.A n ⊕ a.A) K,
      norm u (aeval (chooseRows a R b p s y σ F j) f) ≤ a.scalar D (y (σ j)) p s u f) :
    OpenMove r (n*a.B) fun w : D → u.integer ↦
      Met a R b p s u (revise u D y (σ j) w) σ G := by
  obtain ⟨e,he⟩ := he
  let Y := chooseRows a R b p s y σ F
  let f := replacement a.v (mixed a.v Y e) j
  have he' : a.score R b p s u ≤ a.scalar D (y (σ j)) p s u f.val :=
    (he.trans (replacement_ge a.v u Y e j)).trans (hm _)
  let req := scalarRequest u a.A D n (y (σ j)) p s f.val hn hp
  have hf : req.feasible (y (σ j)) u := scalar_feasible _ _ _ _ _ _ _ hn hp _
  have hd : req.d ≤ n*a.B :=
    Nat.mul_le_mul_left n ((mem_restrictTotalDegree _ _ _).mp f.property)
  apply ((req.realize r _ hf).larger hd).weaken
  intro w hw
  let Y' := chooseRows a R b p s (revise u D y (σ j) w) σ G
  have hY (i : a.J) (h : i ≠ j) : Y' i = Y i := by
    simp only [Y',Y,chooseRows,hi i h,revise_idle D y _ _ (σ.injective.ne h)]
  apply reachable a.v u Y e j Y' hY
  have hc := (scalar_met u a.A D n (y (σ j)) p s hn hp f.val _).mp hw
  have hy : Y' j = noisy (samples a.A ∅ n (after u D (y (σ j)) w) p) s := by
    simp [Y', chooseRows,hj,revise_active]
  rw [hy]
  exact he'.trans hc

include hn hp in
theorem hold_mask (D : Finset Ω) (i : Fin N) (he : Met a R b p s u y σ F) :
    OpenMove r (n*a.B) fun w : D → u.integer ↦
      Met a R b p s u (revise u D y i w) σ F := by
  by_cases h : ∃ j ∈ F, σ j = i
  · obtain ⟨j,hj,rfl⟩ := h
    apply column_open a R b p s r y σ F hn hp D F j hj (fun _ _ ↦ Iff.rfl) he
    intro f
    simp only [chooseRows,if_pos hj]
    exact scalar_upper u a.A D n p s f (y (σ j))
  · apply OpenMove.trivial
    intro w
    have hh : chooseRows a R b p s (revise u D y i w) σ F = chooseRows a R b p s y σ F := by
      funext j
      rw [chooseRows,chooseRows]
      split
      · next hj => rw [revise_idle D y _ _ (fun he ↦ h ⟨j,hj,he⟩)]
      · rfl
    unfold Met
    rw [hh]
    exact he

include hn hp in
theorem gain_mask (j : a.J) (hj : j ∉ F) (he : Met a R b p s u y σ F)
    (hm : ∀ f, a.scalar R (y (σ j)) p s u f = a.scalar R b p s u f) :
    OpenMove r (n*a.B) fun w : R → u.integer ↦
      Met a R b p s u (revise u R y (σ j) w) σ (insert j F) := by
  apply column_open a R b p s r y σ F hn hp R (insert j F) j
    (Finset.mem_insert_self ..) (fun i hi ↦ by simp [hi]) he
  intro f
  rw [chooseRows,if_neg hj,hm]
  exact le_rfl

omit [Fintype Ω] in
theorem missing_mask (hs : s ≠ 0) (hne : ¬ Met a R b p s u y σ F) :
    ∃ G j, j ∉ G ∧ Met a R b p s u y σ G ∧ ¬ Met a R b p s u y σ (insert j G) := by
  induction F using Finset.induction_on with
  | empty => exact (hne (met_empty a R b p s y σ u hs)).elim
  | @insert j F hj ih =>
    by_cases h : Met a R b p s u y σ F
    · exact ⟨F,j,hj,h,hne⟩
    · exact ih h

theorem attain_mask [Nonempty a.J] (hs : s ≠ 0)
    (he : Met a R b p s u y σ Finset.univ)
    (hm : ∀ i f, a.scalar R (y i) p s u f = a.scalar R b p s u f)
    {t : K} (ht : u s ≤ u t) (f : MvPolynomial (Rows a.A n ⊕ a.A) K)
    (hf : f.totalDegree ≤ a.B) :
    ∃ j, a.scalar R b p t u f ≤ a.scalar ∅ (y (σ j)) p t u f := by
  have he' : chooseRows a R b p s y σ Finset.univ =
      fun j ↦ noisy (samples a.A ∅ n (y (σ j)) p) s := by
    funext i
    simp [chooseRows]
  unfold Met at he
  rw [he'] at he
  have h (j : a.J) (g : MvPolynomial (Rows a.A n ⊕ a.A) K) :
      a.scalar ∅ (y (σ j)) p s u g ≤ a.scalar R b p s u g :=
    (scalar_upper u a.A R n p s g (y (σ j))).trans (hm (σ j) g).le
  exact mixed_pick u (samples a.A R n b p) (fun j ↦ samples a.A ∅ n (y (σ j)) p)
    a.v hs ht h he f hf

end ValueSearch

end

/-!
# Numerical tests for score comparison and masked attainment

All quantified choices are finite. In particular each valuation comparison
only involves the determinant of a square matrix of point evaluations.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier WeightedCube.Table
open scoped Classical

variable {K k Γ Ω : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [DecidableEq Ω] {u : Valuation K Γ} {n N g : ℕ}
    (a : Observer Ω K n) (R : Finset Ω) (b : Ω → K) (p : MvPolynomial Ω K) (s : K)
    (lift : k → u.integer) (node : Fin g → k)

abbrev Sites (a : Observer Ω K n) (R : Finset Ω) (g : ℕ) := a.J → Site a.A R n g

def pick (A : Finset Ω) (z : Option (Ω → K)) (v : Site A R n g)
    (i : Rows A n ⊕ A) : K :=
  match z with
  | none => look A R b p s lift node v i
  | some c => data A n c p i + s*nodeValue lift node (v.2 i)

def viewAt (A : Finset Ω) (z : Option (Ω → K)) :=
  match z with
  | none => noisy (samples A R n b p) s
  | some c => noisy (samples A ∅ n c p) s

omit [Field k] in
theorem pick_look (A : Finset Ω) (c : Ω → K) (v : Site A R n g) (w : ↥(∅ : Finset Ω) → Fin g) :
    pick R b p s lift node A (some c) v = look A ∅ c p s lift node (w,v.2) := by
  have he : after u ∅ c (lift ∘ node ∘ w) = c := by
    funext i
    simp [after,moved,extend]
  funext i
  simp only [pick,look,he]

def sampleMatrix (z : a.J → Option (Ω → K)) (c : Sites a R g) :=
  read a.v (fun j ↦ inspect _ (pick R b p s lift node a.A (z j) (c j)))

variable [Fintype Ω] (r : Data u k) (hl : Function.RightInverse lift r.red)
    (hnod : Function.Injective node) (hn : 1 ≤ n) (hp : Bounded n p)
    (hsize : n*a.B < g) (hs : s ≠ 0)

include hl hnod hn hp hsize in
theorem hit_iff (z : a.J → Option (Ω → K)) (w : Γ) :
    (∃ e, w ≤ u (mixed a.v (fun j ↦ viewAt (n := n) R b p s a.A (z j)) e).det) ↔
    ∃ c, w ≤ u (sampleMatrix a R b p s lift node z c).det := by
  let A := fun (j : a.J) ↦ pick (n := n) R b p s lift node a.A (z j)
  apply reaches_iff u a.v (V := fun _ ↦ Site a.A R n g) A
  · intro j f v
    dsimp only [A]
    cases z j with
    | none => exact look_le _ _ _ _ _ _ _ _ _
    | some c =>
      rw [pick_look R b p s lift node a.A c v (fun i ↦ (Finset.notMem_empty _ i.property).elim)]
      exact look_le _ _ _ _ _ _ _ _ _
  · intro j f
    dsimp only [A]
    have hf : f.val.totalDegree ≤ a.B := (mem_restrictTotalDegree _ _ _).mp f.property
    cases z j with
    | none => exact look_attains a.A R b p s lift node r hl hnod hn hp hsize _ hf
    | some c =>
      obtain ⟨v,hv⟩ := look_attains a.A ∅ c p s lift node r hl hnod hn hp hsize _ hf
      refine ⟨(fun _ ↦ ⟨0,by omega⟩,v.2),?_⟩
      rw [pick_look R b p s lift node a.A c _ v.1]
      exact hv

def ordinary (c : Sites a R g) :=
  sampleMatrix a R b p s lift node (fun _ ↦ none) c

include hl hnod hn hp hsize hs in
theorem score_ge (w : Γ) :
    w ≤ a.score R b p s u ↔ ∃ c, w ≤ u (ordinary a R b p s lift node c).det := by
  unfold ordinary
  rw [← hit_iff a R b p s lift node r hl hnod hn hp hsize]
  constructor
  · intro h
    obtain ⟨e,_,he⟩ := attain_minor u a.v (samples a.A R n b p) hs
    exact ⟨e,h.trans he.le⟩
  · rintro ⟨e,h⟩
    exact h.trans (minor_le u a.v (samples a.A R n b p) s e)

include hl hnod hn hp hsize hs in
theorem score_le (w : Γ) :
    a.score R b p s u ≤ w ↔ ∀ c, u (ordinary a R b p s lift node c).det ≤ w := by
  have h := score_ge a R b p s lift node r hl hnod hn hp hsize hs
  constructor
  · intro h' c
    exact ((h _).mpr ⟨c,le_rfl⟩).trans h'
  · intro h'
    obtain ⟨c,hc⟩ := (h _).mp le_rfl
    exact hc.trans (h' c)

include hl hnod hn hp hsize hs in
theorem compare_iff (R' : Finset Ω) (b' : Ω → K) :
    a.score R b p s u ≤ a.score R' b' p s u ↔
    ∃ c', ∀ c, u (ordinary a R b p s lift node c).det ≤
      u (ordinary a R' b' p s lift node c').det := by
  rw [score_ge a R' b' p s lift node r hl hnod hn hp hsize hs]
  exact exists_congr (fun _ ↦ score_le a R b p s lift node r hl hnod hn hp hsize hs _)

def select (y : Pool Ω K N) (σ : a.J ↪ Fin N) (F : Finset a.J) (j : a.J) :=
  if j ∈ F then some (y (σ j)) else none

include hl hnod hn hp hsize hs in
theorem met_iff (y : Pool Ω K N) (σ : a.J ↪ Fin N) (F : Finset a.J) :
    Met a R b p s u y σ F ↔
    ∃ c', ∀ c, u (ordinary a R b p s lift node c).det ≤
      u (sampleMatrix a R b p s lift node (select a y σ F) c').det := by
  have h : chooseRows a R b p s y σ F =
      fun j ↦ viewAt (n := n) R b p s a.A (select a y σ F j) := by
    funext j
    by_cases h : j ∈ F <;> simp [chooseRows,select,viewAt,h]
  rw [Met,h,hit_iff a R b p s lift node r hl hnod hn hp hsize]
  exact exists_congr (fun _ ↦ score_le a R b p s lift node r hl hnod hn hp hsize hs _)

end ValueSearch

end

/-!
# A finite roster of score comparisons

Rows for the extra degree D are monomials. The cardinalities and the
integer threshold D can be fixed without seeing any coefficient of a
polynomial identity. An array of sufficiently many centers then meets
any hidden list with these cardinality and degree bounds.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Module Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ] [Fintype α]
    [Fintype ι] [DecidableEq Ω] (P : Plan Ω K Γ k α ι) (D N : ℕ)

def wide (i : α) := standardObserver K P.n (P.a i).A D

abbrev Task := Σ i : α, Mask (wide P D i) N

def workload := Fintype.card (Task P D N)

def extra := cost P.a + (fees P.common + (workload P D N + 1) * (P.n*D))

structure Sheet (Ω K α : Type) (N : ℕ) where
  anchor : State Ω K α
  points : Pool Ω K N

variable {N}

namespace Sheet

variable (x : Sheet Ω K α N)

def slot (j : Fin N) : State Ω K α := ⟨x.points j,x.anchor.refs⟩

def start (N : ℕ) (a : State Ω K α) : Sheet Ω K α N := ⟨a,fun _ ↦ a.center⟩

def replace (j : Fin N) (R : Finset Ω) (w : R → P.u.integer) : Sheet Ω K α N :=
  ⟨x.anchor,revise P.u R x.points j w⟩

@[simp] theorem replace_anchor (j : Fin N) (R : Finset Ω) (w : R → P.u.integer) :
    (replace P x j R w).anchor = x.anchor := rfl

theorem replace_other (i j : Fin N) (R : Finset Ω) (w : R → P.u.integer) (h : i ≠ j) :
    (replace P x j R w).slot i = x.slot i := by
  simp only [slot,replace,revise_idle R x.points _ _ h]

def meets (t : Task P D N) : Prop :=
  Met (wide P D t.1) (x.anchor.refs t.1) x.anchor.center P.p P.s P.u x.points t.2.1 t.2.2

def missing := Finset.univ.filter (fun i : Task P D N ↦ ¬ meets P D x i)

def Complete := ∀ i, meets P D x i

structure Valid : Prop where
  first : P.Legal x.anchor
  each : ∀ j, P.Legal (x.slot j)
  weak : ∀ j, P.Weak x.anchor (x.slot j)
  stable : ∀ j, Stable P.a x.anchor.refs x.anchor.center P.p P.s (x.points j) P.u

def Still := P.Terminal x.anchor ∧ ∀ j, P.Terminal (x.slot j)

theorem valid_start (N : ℕ) (a : State Ω K α) (ha : P.Legal a) :
    Valid P (start N a) :=
  ⟨ha,fun _ ↦ ha,fun _ _ ↦ le_rfl,fun _ _ _ _ _ ↦ rfl⟩

theorem missing_le : (missing P D x).card ≤ workload P D N := Finset.card_le_univ _

end Sheet

theorem wide_pos (i : α) : 0 < Fintype.card (wide P D i).J := by
  unfold wide
  rw [standard_rows]
  exact Nat.choose_pos (Nat.le_add_left _ _)

theorem workload_bound {H : ℕ} (h : ∀ i, Fintype.card (wide P D i).J ≤ H) :
    workload P D N ≤ Fintype.card α * (2*(N+1))^H := by
  unfold workload Task
  rw [Fintype.card_sigma]
  have upper (i : α) : Fintype.card (Mask (wide P D i) N) ≤ (2*(N+1))^H := by
    let J := (wide P D i).J
    have hi : Function.Injective (fun f : J ↪ Fin N ↦ (f : J → Fin N)) :=
      fun _ _ he ↦ Function.Embedding.ext (fun j ↦ congrFun he j)
    have hl := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fun,Fintype.card_fin] at hl
    change Fintype.card ((J ↪ Fin N) × Finset J) ≤ _
    rw [Fintype.card_prod,Fintype.card_finset,mul_comm _ (2 ^ _)]
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < 2*(N+1) by omega) (h i))
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ upper i)

end ValueSearch

end

/-!
# Numbered samples and determinant slots

Permute the observed labels once. The choice of the permutation does
not affect whether a trial succeeds. The matrix size and every one of
its monomial degrees are fixed once the tuple lengths have been fixed.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Matrix MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

attribute [local instance] testFinite

variable {K Ω I I' : Type} [Field K] [DecidableEq Ω] {d B t w g N : ℕ} {A R : Finset Ω}

abbrev Wire (t d : ℕ) := (Fin t → Fin (d+1)) ⊕ Fin t
abbrev Port (t d B : ℕ) := ↥(supportSet (Wire t d) B)
abbrev Cell (t w d B : ℕ) := Port t d B × (Fin w ⊕ Wire t d)

def wire (d : ℕ) (a : Fin t ≃ A) : Wire t d ≃ (Rows A d ⊕ A) :=
  (a.arrowCongr (Equiv.refl (Fin (d+1)))).sumCongr a

def renamePowers (B : ℕ) (e : I ≃ I') :
    ↥(supportSet I B) ≃ ↥(supportSet I' B) :=
  (Finsupp.equivCongrLeft e).subtypeEquiv (fun p ↦ by
    change p.sum (fun _ z ↦ z) ≤ B ↔
      ((Finsupp.equivCongrLeft e) p).sum (fun _ z ↦ z) ≤ B
    rw [Finsupp.equivCongrLeft_apply,Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.sum_mapDomain_index_inj e.injective])

@[simp]
theorem renamePowers_val (e : I ≃ I') (i : supportSet I B) :
    (renamePowers B e i).val = i.val.mapDomain e :=
  Finsupp.equivMapDomain_eq_mapDomain _ _

def port (K : Type) [Field K] (d B : ℕ) (a : Fin t ≃ A) :
    Port t d B ≃ (standardObserver K d A B).J := renamePowers B (wire d a)

def number (K : Type) [Field K] (d B g : ℕ) (a : Fin t ≃ A) (r : Fin w ≃ R) :
    (Cell t w d B → Fin g) ≃ Sites (standardObserver K d A B) R g :=
  (Equiv.curry _ _ _).trans ((port K d B a).arrowCongr
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((r.arrowCongr (Equiv.refl _)).prodCongr ((wire d a).arrowCongr (Equiv.refl _)))))

omit [DecidableEq Ω] in
theorem first_cell (a : Fin t ≃ A) (r : Fin w ≃ R) (c : Cell t w d B → Fin g)
    (i : Port t d B) (j : Fin w) :
    (number K d B g a r c (port K d B a i)).1 (r j) = c (i,.inl j) := by
  change c ((port K d B a).symm (port K d B a i),.inl (r.symm (r j))) = _
  simp

omit [DecidableEq Ω] in
theorem second_cell (a : Fin t ≃ A) (r : Fin w ≃ R) (c : Cell t w d B → Fin g)
    (i : Port t d B) (j : Wire t d) :
    (number K d B g a r c (port K d B a i)).2 (wire d a j) = c (i,.inr j) := by
  change c ((port K d B a).symm (port K d B a i),.inr ((wire d a).symm (wire d a j))) = _
  simp

def powersMatrix {T : Type} [CommSemiring T] (v : Port t d B → Wire t d → T) :
    Matrix (Port t d B) (Port t d B) T :=
  Matrix.of (fun i j ↦ ∏ h, (v j h) ^ (i.val h))

variable (a : Fin t ≃ A)

omit [DecidableEq Ω] in
theorem powers_val (i : Port t d B) (x : Rows A d ⊕ A → K) :
    inspect _ x ((standardObserver K d A B).v (port K d B a i)) =
    ∏ h, x (wire d a h) ^ i.val h := by
  change aeval x ((std K (supportSet _ B)) (renamePowers B (wire d a) i)).val = _
  rw [std_apply,renamePowers_val,aeval_monomial,map_one,one_mul,
    Finsupp.prod_mapDomain_index_inj (wire d a).injective,Finsupp.prod_fintype _ _ (by simp)]

omit [DecidableEq Ω] in
theorem numbered_det (v : (standardObserver K d A B).J → Rows A d ⊕ A → K) :
    (read (standardObserver K d A B).v (fun j ↦ inspect _ (v j))).det =
    (powersMatrix (fun j h ↦ v (port K d B a j) (wire d a h))).det := by
  rw [← Matrix.det_submatrix_equiv_self (port K d B a)]
  apply congrArg Matrix.det
  ext i j
  exact powers_val a i _

def pattern (K : Type) [Field K] (d B N : ℕ) (a : Fin t ≃ A) :
    (Port t d B ↪ Fin N) × Finset (Port t d B) ≃ Mask (standardObserver K d A B) N :=
  ((port K d B a).embeddingCongr (Equiv.refl _)).prodCongr (port K d B a).finsetCongr

omit [DecidableEq Ω] in
theorem pattern_apply (y : Pool Ω K N) (σ : Port t d B ↪ Fin N)
    (F : Finset (Port t d B)) (j : Port t d B) :
    let h := pattern K d B N a (σ,F)
    select (standardObserver K d A B) y h.1 h.2 (port K d B a j) =
      if j ∈ F then some (y (σ j)) else none := by
  simp [pattern,select,Finset.mem_map_equiv,Function.Embedding.congr_apply]

end ValueSearch

end

/-!
# A score-only acceptance predicate for a single-center move

A trial checks the old common conditions, the ordinary scores and the
mixed determinant comparisons. No unknown coefficient list occurs in it.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ] [Fintype α]
    [Fintype ι] [LinearOrder Ω] [Fintype Ω] (P : Plan Ω K Γ k α ι) (D : ℕ) {N : ℕ}

namespace Sheet

variable (x y : Sheet Ω K α N)

def Progress : Prop :=
  (∀ i, meets P D x i → meets P D y i) ∧
    ∃ i, ¬ meets P D x i ∧ meets P D y i

def Win (j : Fin N) (R : Finset Ω) (w : R → P.u.integer) : Prop :=
  R.card ≤ P.width ∧
  Satisfied P.common (after P.u R (x.points j) w) P.u ∧
  Keeps P.a x.anchor.refs (x.points j) P.p P.s (after P.u R (x.points j) w) P.u ∧
  Progress P D x (replace P x j R w)

omit [Fintype Ω] in
theorem progress_lt (h : Progress P D x y) :
    (missing P D y).card < (missing P D x).card := by
  obtain ⟨hp,i,hi,hg⟩ := h
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h ↦
      (Finset.mem_filter.mp hj).2 (hp _ h)⟩
  · intro he
    exact (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))).2 hg

theorem valid_win (hx : Valid P x) (hs : Still P x)
    (j : Fin N) (R : Finset Ω) (w : R → k) (hw : ∀ i, w i ∈ P.grid)
    (h : Win P D x j R (P.lift ∘ w)) :
    Valid P (replace P x j R (P.lift ∘ w)) := by
  obtain ⟨hR,hg,hk,_⟩ := h
  let w' := P.lift ∘ w
  have he : (replace P x j R w').slot j =
      ⟨after P.u R (x.points j) w',x.anchor.refs⟩ := by
    simp [slot,replace,revise_active]
  have hm : Stable P.a x.anchor.refs x.anchor.center P.p P.s
      (after P.u R (x.points j) w') P.u := by
    intro i t ht f
    exact ((P.a i).stable P.r _ R (x.points j) P.p P.s P.hn P.hp P.hs
      (P.large i) w' (hs.2 j R hR i) (hk i) t ht f).trans (hx.stable j i t ht f)
  refine ⟨hx.first,?_,?_,?_⟩
  · intro i
    by_cases hij : i = j
    · subst i
      rw [he]
      exact ⟨P.closed _ (hx.each j).allowed R w hw,hx.first.size,hg⟩
    · rw [replace_other P _ _ _ _ _ hij]
      exact hx.each i
  · intro i
    rw [replace_anchor]
    by_cases hij : i = j
    · subst i
      rw [he]
      exact fun l ↦ (hx.weak j l).trans (hk l)
    · rw [replace_other P _ _ _ _ _ hij]
      exact hx.weak i
  · intro i
    simp only [replace]
    by_cases hij : i = j
    · subst i
      rw [revise_active]
      exact hm
    · rw [revise_idle _ _ _ _ hij]
      exact hx.stable i

theorem preserve (j : Fin N) (R : Finset Ω) :
    OpenMove P.r (workload P D N * (P.n * D))
      (fun w : R → P.u.integer ↦ ∀ i, meets P D x i → meets P D (replace P x j R w) i) := by
  have h (i : Task P D N) : OpenMove P.r (P.n * D)
      (fun w : R → P.u.integer ↦ meets P D x i → meets P D (replace P x j R w) i) := by
    by_cases he : meets P D x i
    · exact (hold_mask (wide P D i.1) (x.anchor.refs i.1) x.anchor.center P.p P.s
        P.r x.points i.2.1 i.2.2 P.hn P.hp R j he).weaken (fun _ hw _ ↦ hw)
    · exact OpenMove.trivial (fun _ hi ↦ (he hi).elim)
  have h₀ := OpenMove.family (r := P.r) Finset.univ (fun _ ↦ P.n * D)
    (fun i (w : R → P.u.integer) ↦ meets P D x i → meets P D (replace P x j R w) i)
    (fun i _ ↦ h i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h₀
  exact h₀.weaken fun _ hw i ↦ hw i (Finset.mem_univ _)

theorem progress (hx : Valid P x) (hc : ¬ Complete P D x) :
    ∃ i j, OpenMove P.r ((workload P D N + 1) * (P.n * D))
      (fun w : x.anchor.refs i → P.u.integer ↦
        Progress P D x (replace P x j (x.anchor.refs i) w)) := by
  unfold Complete at hc
  push Not at hc
  obtain ⟨⟨i,σ,F⟩,hi⟩ := hc
  let a := wide P D i
  obtain ⟨G,l,hl,h₀,h₁⟩ := missing_mask a (x.anchor.refs i) x.anchor.center
    P.p P.s x.points σ F P.hs hi
  have h := gain_mask a (x.anchor.refs i) x.anchor.center P.p P.s P.r x.points σ G P.hn
    P.hp l hl h₀ (fun f ↦ hx.stable (σ l) i P.s le_rfl f)
  refine ⟨i,σ l,?_⟩
  rw [Nat.add_mul,one_mul]
  exact ((preserve P D x (σ l) _).both h).weaken fun _ hw ↦
    ⟨hw.1,⟨i,σ,insert l G⟩,h₁,hw.2⟩

theorem win_exists (hx : Valid P x) (hs : Still P x) (hc : ¬ Complete P D x)
    (small : ∀ i, (P.a i).count ≤ P.width) (hz : extra P D N < P.grid.card) :
    ∃ j : Fin N, ∃ R : Finset Ω, ∃ w : R → k, (∀ i, w i ∈ P.grid) ∧
      Win P D x j R (P.lift ∘ w) := by
  obtain ⟨i,j,h⟩ := progress P D x hx hc
  let R := x.anchor.refs i
  have hR : R.card ≤ P.width := (hx.first.size i).trans (small i)
  have ht := (all_maintain P.r P.common (x.points j) R (hx.each j).good).both h
  obtain ⟨w,hw,⟨hg,hm⟩,hk,_⟩ := phase_two_grid P.r P.a x.anchor.refs R (x.points j)
    P.p P.s P.hn P.hp P.hs P.grid P.lift P.hl P.large (hs.2 j R hR) ht hz
  exact ⟨j,R,w,hw,hR,hg,hk,hm⟩

end Sheet
end ValueSearch

end

/-!
# All hidden scalar probes at once

For every test, fewer than h centers can have a strict loss, where h
counts the rows of its observer. Summing these exceptional counts
supplies a common comparison point. The algorithm outputs the frozen
anchor and does not need to identify this comparison point.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι β : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    (P : Plan Ω K Γ k α ι) (D : ℕ) {N : ℕ}

namespace Sheet

variable (x : Sheet Ω K α N) (hx : Valid P x) (hc : Complete P D x)

def defect (w : P.Auxiliary) :=
  Finset.univ.filter (fun i : Fin N ↦ ¬ w.matchesReference x.anchor (x.slot i))

include hx hc in
theorem defect_lt (w : P.Auxiliary) (hd : w.f.totalDegree ≤ D) :
    (defect P x w).card < Fintype.card (wide P D w.i).J := by
  by_contra! h
  let E := defect P x w
  have he : Fintype.card (wide P D w.i).J ≤ Fintype.card E := by
    rw [Fintype.card_coe]
    exact h
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  let σ := g.trans (Function.Embedding.subtype (· ∈ E))
  letI : Nonempty (wide P D w.i).J := Fintype.card_pos_iff.mp (wide_pos P D w.i)
  obtain ⟨j,hj⟩ := attain_mask (wide P D w.i) (x.anchor.refs w.i) x.anchor.center P.p P.s
    x.points σ P.hs (hc ⟨w.i,σ,Finset.univ⟩)
    (fun i f ↦ hx.stable i w.i P.s le_rfl f) w.scale w.f hd
  have hs := hx.stable (σ j) w.i w.t w.scale w.f
  have hm : w.matchesReference x.anchor (x.slot (σ j)) := by
    have hu := scalar_upper P.u (P.a w.i).A (x.anchor.refs w.i) P.n P.p w.t w.f
      (x.points (σ j))
    exact (hu.trans hs.le).antisymm hj
  exact (Finset.mem_filter.mp (g j).property).2 hm

variable [Fintype β] {H : ℕ} (hrows : ∀ i, Fintype.card (wide P D i).J ≤ H)

include hx hc hrows in
theorem joint (F : β → P.Auxiliary) (hd : ∀ i, (F i).f.totalDegree ≤ D)
    (hN : Fintype.card β * H < N) :
    ∃ j : Fin N, ∀ i, (F i).matchesReference x.anchor (x.slot j) := by
  let E := Finset.univ.biUnion fun i ↦ defect P x (F i)
  have he : E.card ≤ Fintype.card β * H := by
    apply Finset.card_biUnion_le.trans
    have h (i : β) : (defect P x (F i)).card ≤ H :=
      (defect_lt P D x hx hc (F i) (hd i)).le.trans (hrows _)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  by_contra! h
  have hfull : E = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨i,hi⟩ := h j
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi⟩⟩
  rw [hfull,Finset.card_univ,Fintype.card_fin] at he
  exact hN.not_ge he

include hx hc hrows in
theorem comparison (B : P.ListOfTests β) (hs : Still P x)
    (hd : ∀ i, (B.tests x.anchor i).f.totalDegree ≤ D)
    (hN : Fintype.card β * H < N) :
    ∃ j, Plan.ComparisonPoints B x.anchor (x.slot j) := by
  obtain ⟨j,hj⟩ := joint P D x hx hc hrows (B.tests x.anchor) hd hN
  exact ⟨j,hx.first,hs.1,hx.each j,hs.2 j,rfl,hx.stable j,hj⟩

end Sheet
end ValueSearch

end

/-!
# Restart tests and a single decreasing clock

The numerical restart test needs no enlargement score. It may try a
bounded sparse shift of *any* chart center and any bounded replacement
for one set of free labels. Strict observer improvement suffices.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial Weighted.Gauss WeightedCube.Carrier
open scoped Classical

variable {K Γ k Ω α ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ] [Fintype α]
    [Fintype ι] [LinearOrder Ω] [Fintype Ω] (P : Plan Ω K Γ k α ι) (D : ℕ) {N : ℕ}

namespace Sheet

variable (x y : Sheet Ω K α N)

def source : Option (Fin N) → State Ω K α
  | none => x.anchor
  | some j => x.slot j

def reset (o : Option (Fin N)) (i : α) (R E : Finset Ω)
    (w : R → P.u.integer) : State Ω K α :=
  ⟨after P.u R (x.source o).center w,Function.update x.anchor.refs i E⟩

def better (a : State Ω K α) : Prop :=
  Satisfied P.common a.center P.u ∧ P.Weak x.anchor a ∧
    ∃ j, P.price x.anchor j < P.price a j

def accept (o : Option (Fin N)) (i : α) (R E : Finset Ω) (w : R → k) : Prop :=
  R.card ≤ P.width + P.width ∧ E.card ≤ (P.a i).count ∧
  (∀ j, w j ∈ P.grid) ∧ better P x (reset P x o i R E (P.lift ∘ w))

def Jump : Prop :=
  ∃ o i R E w, accept P x o i R E w ∧
    y = start N (reset P x o i R E (P.lift ∘ w))

def Move : Prop :=
  ∃ (j : Fin N) (R : Finset Ω) (w : R → k), (∀ i, w i ∈ P.grid) ∧ Win P D x j R (P.lift ∘ w) ∧
    y = replace P x j R (P.lift ∘ w)

def Quiet : Prop := ¬ ∃ y, Jump P x y
def Fixed : Prop := Quiet P x ∧ ¬ ∃ y, Move P D x y

def Step : Prop :=
  Jump P x y ∨ (Quiet P x ∧ Move P D x y) ∨ (Fixed P D x ∧ y = x)

variable (hx : Valid P x)

include hx in
omit [Fintype Ω] in
theorem source_valid (o : Option (Fin N)) : P.Legal (x.source o) ∧ P.Weak x.anchor (x.source o) := by
  cases o with
  | none => exact ⟨hx.first,fun _ ↦ le_rfl⟩
  | some j => exact ⟨hx.each j,hx.weak j⟩

include hx in
omit [Fintype Ω] in
theorem jump_valid (h : Jump P x y) :
    Valid P y ∧ P.Weak x.anchor y.anchor ∧ ∃ j, P.price x.anchor j < P.price y.anchor j := by
  obtain ⟨o,i,R,E,w,⟨_,hE,hw,hg,hle,hlt⟩,rfl⟩ := h
  refine ⟨valid_start P _ _ ?_,hle,hlt⟩
  refine ⟨P.closed _ (source_valid P x hx o).1.allowed R _ hw,?_,hg⟩
  intro j
  by_cases he : j = i
  · subst j
    simpa [reset] using hE
  · simp only [reset,Function.update_of_ne he]
    exact hx.first.size _

include hx in
omit [Fintype Ω] in
theorem jump_of_gain (o : Option (Fin N)) (a : State Ω K α) (h : P.Gain (x.source o) a)
    (hs : ∀ j, (P.a j).count ≤ P.width) :
    Jump P x (start N a) := by
  have hw := (source_valid P x hx o).2
  obtain ⟨j,hj⟩ := Plan.Gain.strict P _ _ h
  obtain ⟨i,S,hS,_,_,⟨v,hv,he⟩,_,hr⟩ := h.choice
  have hsize := (Finset.card_union_le ((x.source o).refs i) S).trans
    (Nat.add_le_add ((h.before.size i).trans (hs i)) hS)
  let R := (x.source o).refs i ∪ S
  have h₀ : (x.source o).refs = x.anchor.refs := by cases o <;> rfl
  have h₁ : Function.update x.anchor.refs i (a.refs i) = a.refs := by
    funext l
    by_cases h : l = i
    · subst l
      simp
    · rw [Function.update_of_ne h,hr _ h,h₀]
  have h₂ : reset P x o i R (a.refs i) (P.lift ∘ v) = a := by
    rw [reset,h₁,← he]
  refine ⟨o,i,R,a.refs i,v,⟨hsize,h.after.size i,hv,?_⟩,by rw [h₂]⟩
  rw [h₂]
  exact ⟨h.after.good,hw.trans P _ _ _ h.weak,j,(hw j).trans_lt hj⟩

include hx in
theorem still_of_quiet [Infinite k] (h : Quiet P x) (hs : ∀ j, (P.a j).count ≤ P.width) :
    Still P x := by
  have ht (o : Option (Fin N)) : P.Terminal (x.source o) := by
    by_contra he
    obtain ⟨a,hg⟩ := P.improve _ (source_valid P x hx o).1 he
    exact h ⟨_,jump_of_gain P x hx o a hg hs⟩
  exact ⟨ht none,fun j ↦ ht (some j)⟩

include hx in
theorem fixed_complete [Infinite k] (h : Fixed P D x)
    (hs : ∀ j, (P.a j).count ≤ P.width) (hz : extra P D N < P.grid.card) :
    Still P x ∧ Complete P D x := by
  have ht := still_of_quiet P x hx h.1 hs
  refine ⟨ht,?_⟩
  by_contra hh
  obtain ⟨j,R,w,hw,hg⟩ := win_exists P D x hx ht hh hs hz
  exact h.2 ⟨_,j,R,w,hw,hg,rfl⟩

end Sheet
end ValueSearch

end
