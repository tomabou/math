import WeightedEdmonds.Local.Relations

/-!
# Sparse finite probes for polynomial nonvanishing

A polynomial of degree at most D can be tested on points supported on
at most D coordinates. The number of probes is polynomial in the ambient
dimension and grid side for fixed D, and the grid need not contain zero.
-/

noncomputable section
namespace WSlope.Param.Init

open Global MvPolynomial WScaling.Polynomial

variable {n D s : Nat} {K : Type} [Field K] {G : Finset K}

abbrev Probe (n D : Nat) (G : Finset K) :=
  Σ k : Fin (D+1), Block k.val (Fin n) × (Fin k.val → ↥G)

def point (z : Probe n D G) : Fin n → K :=
  extendBlock z.2.1 (fun i => (z.2.2 i).val)

theorem restrict_degree (e : Block s (Fin n)) (F : Poly n K) :
    (restrictTo e F).totalDegree ≤ F.totalDegree := by
  apply affine_degree
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [extendBlock_apply,totalDegree_X]
  · rw [extendBlock_zero _ _ hi]
    simp

theorem restrict_eval (e : Block s (Fin n)) (F : Poly n K) (x : Fin s → K) :
    eval x (restrictTo e F) = eval (extendBlock e x) F := by
  unfold restrictTo
  rw [eval_substitution]
  apply congrArg (fun v => eval v F)
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [extendBlock_apply,extendBlock_apply,eval_X]
  · rw [extendBlock_zero _ _ hi,extendBlock_zero _ _ hi,map_zero]

theorem sparse_hit (F : Poly n K) (hn : F ≠ 0) (hd : F.totalDegree ≤ D)
    (hg : D < G.card) :
    ∃ z : Probe n D G, eval (point z) F ≠ 0 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have hsize : a.support.card ≤ D := by
    apply le_trans _ ((le_totalDegree ha).trans hd)
    rw [Finsupp.sum]
    have hv (i : Fin n) (hi : i ∈ a.support) : 1 ≤ a i :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    simpa using (Finset.sum_le_sum (s := a.support) hv)
  let e : Block a.support.card (Fin n) :=
    ⟨fun i => (a.support.equivFin.symm i).val,Subtype.val_injective.comp
      a.support.equivFin.symm.injective⟩
  have hr : (a.support : Set (Fin n)) ⊆ Set.range e := by
    intro i hi
    exact ⟨a.support.equivFin ⟨i,hi⟩,congrArg Subtype.val (a.support.equivFin.symm_apply_apply _)⟩
  have he : restrictTo e F ≠ 0 := by
    let b := Finsupp.comapDomain e a e.injective.injOn
    have hm : Finsupp.mapDomain e b = a :=
      Finsupp.mapDomain_comapDomain e e.injective a hr
    intro hz
    have hh := restrict_coeff e F b
    rw [hz,coeff_zero,hm] at hh
    exact (mem_support_iff.mp ha) hh.symm
  obtain ⟨x,hx,hf⟩ := hit _ he G ((restrict_degree e F).trans_lt (hd.trans_lt hg))
  rw [restrict_eval] at hf
  exact ⟨⟨⟨a.support.card,Nat.lt_succ_of_le hsize⟩,e,fun i => ⟨x i,hx i⟩⟩,hf⟩

end WSlope.Param.Init

end

/-!
# A bounded test for whether one local condition can still be met

With a set of coordinates already fixed, polynomial nonvanishing is
witnessed by assigning at most D further coordinates to grid values.
Each condition may have its own witness assignment.
-/

noncomputable section
namespace WSlope.Param.Init

open MvPolynomial WScaling.Polynomial

variable {I K : Type} [Field K] {n D : Nat} {G : Finset K}

def combine (S : Finset (Fin n)) (x y : Fin n → K) : Fin n → K :=
  fun i => if i ∈ S then x i else y i

def guarded (D : Nat) (p : I → (Fin n → K) → Prop) : Prop :=
  ∀ i x, p i x → GuardAt x (p i) D

def feasible (G : Finset K) (D : Nat) (p : I → (Fin n → K) → Prop)
    (S : Finset (Fin n)) (x : Fin n → K) : Prop :=
  ∀ i, ∃ z : Probe n D G, p i (combine S x (point z))

theorem feasible_of_witness {p : I → (Fin n → K) → Prop}
    (hp : guarded D p) (hg : D < G.card)
    {S : Finset (Fin n)} {x : Fin n → K}
    (hw : ∀ i, ∃ y, (∀ j ∈ S, y j = x j) ∧ p i y) :
    feasible G D p S x := by
  intro i
  obtain ⟨y,hy,h⟩ := hw i
  obtain ⟨f,hf,hd,he⟩ := hp i y h
  let v : Fin n → Poly n K := fun j => if j ∈ S then C (x j) else X j
  have hv (w : Fin n → K) : eval w (eval₂Hom C v f) = eval (combine S x w) f := by
    rw [eval_substitution]
    apply congrArg (fun z => eval z f)
    funext j
    by_cases hj : j ∈ S <;> simp [combine,v,hj]
  have hz : eval₂Hom C v f ≠ 0 := by
    have hxy : combine S x y = y := by
      funext j
      by_cases hj : j ∈ S
      · simp [combine,hj,hy j hj]
      · simp [combine,hj]
    intro hn
    have h0 := hv y
    rw [hn,map_zero,hxy] at h0
    exact hf h0.symm
  have ha : ∀ j, (v j).totalDegree ≤ 1 := by
    intro j
    unfold v
    split <;> simp
  obtain ⟨z,hz'⟩ := sparse_hit _ hz ((affine_degree f v ha).trans hd) hg
  rw [hv] at hz'
  exact ⟨z,he _ hz'⟩

theorem feasible_start {p : I → (Fin n → K) → Prop}
    (hp : guarded D p) (hg : D < G.card) (hw : ∀ i, ∃ y, p i y) (x : Fin n → K) :
    feasible G D p ∅ x := by
  apply feasible_of_witness hp hg
  intro i
  obtain ⟨y,hy⟩ := hw i
  exact ⟨y,by simp,hy⟩

theorem feasible_end {p : I → (Fin n → K) → Prop} {x : Fin n → K}
    (hf : feasible G D p Finset.univ x) : ∀ i, p i x := by
  intro i
  obtain ⟨z,hz⟩ := hf i
  have he : combine Finset.univ x (point z) = x := by funext j; simp [combine]
  rw [he] at hz
  exact hz

def replace (x : Fin n → K) (j : Fin n) (t : K) : Fin n → K :=
  fun k => if k = j then t else x k

def axis (x : Fin n → K) (j : Fin n) : Fin n → Poly 1 K :=
  fun k => if k = j then X 0 else C (x k)

theorem axis_degree (x : Fin n → K) (j : Fin n) (k : Fin n) :
    (axis x j k).totalDegree ≤ 1 := by
  unfold axis
  split <;> simp

theorem axis_eval (f : Poly n K) (x : Fin n → K) (j : Fin n) (v : Fin 1 → K) :
    eval v (eval₂Hom C (axis x j) f) = eval (replace x j (v 0)) f := by
  rw [eval_substitution]
  apply congrArg (fun z => eval z f)
  funext k
  by_cases h : k = j <;> simp [replace,axis,h]

variable [Fintype I]

theorem feasible_step {p : I → (Fin n → K) → Prop}
    (hp : guarded D p) (hg : D < G.card) (hs : Fintype.card I * D < G.card)
    {S : Finset (Fin n)} {x : Fin n → K}
    (hw : feasible G D p S x) (j : Fin n) :
    ∃ t ∈ G, feasible G D p (insert j S) (replace x j t) := by
  choose z hz using hw
  let y := fun i => combine S x (point (z i))
  choose f hf hd he using (fun i => hp i (y i) (hz i))
  let h := fun i => eval₂Hom C (axis (y i) j) (f i)
  have hn (i : I) : h i ≠ 0 := by
    have hr : replace (y i) j (y i j) = y i := by funext k; by_cases hk : k=j <;> simp [replace,hk]
    have h0 := axis_eval (f i) (y i) j (fun _ => y i j)
    intro hi
    rw [show eval₂Hom C _ _ = _ from hi,map_zero,hr] at h0
    exact hf i h0.symm
  have hl : (1 : Poly 1 K).totalDegree + ∑ i, (h i).totalDegree < G.card := by
    rw [totalDegree_one,zero_add]
    apply lt_of_le_of_lt _ hs
    apply (Finset.sum_le_sum (fun i _ =>
      (affine_degree (f i) _ (axis_degree (y i) j)).trans (hd i))).trans
    simp
  obtain ⟨v,hv,_,hh⟩ := hit_with h 1 hn one_ne_zero G hl
  refine ⟨v 0,hv 0,feasible_of_witness hp hg ?_⟩
  intro i
  refine ⟨replace (y i) j (v 0),?_,he i _ ?_⟩
  · intro k hk
    by_cases hj : k = j
    · simp [replace,hj]
    have hm := (Finset.mem_insert.mp hk).resolve_left hj
    simp [replace,hj,y,combine,hm]
  · rw [← axis_eval]
    exact hh i

end WSlope.Param.Init

end

/-!
# Adding a global nonvanishing by one affine line

Each local test is true at the endpoint found by the greedy procedure.
The single auxiliary polynomial may instead be nonzero at the starting
point. A line through the two points yields all conditions at once.
-/

noncomputable section
namespace WSlope.Param.Init
open MvPolynomial WScaling.Polynomial
variable {I K : Type} [Field K] [Fintype I] {n D : Nat} {G : Finset K}

def segment (a b : Fin n → K) (t : K) : Fin n → K :=
  fun i => a i + t * (b i - a i)

@[simp] theorem segment_zero (a b : Fin n → K) : segment a b 0 = a := by
  funext i
  simp [segment]

@[simp] theorem segment_one (a b : Fin n → K) : segment a b 1 = b := by
  funext i
  simp [segment]

def ray (a b : Fin n → K) (i : Fin n) : Poly 1 K :=
  C (a i) + X 0 * C (b i - a i)

theorem ray_degree (a b : Fin n → K) (i : Fin n) : (ray a b i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,add_zero])

def onSegment (a b : Fin n → K) (f : Poly n K) := eval₂Hom C (ray a b) f

theorem segment_degree (a b : Fin n → K) (f : Poly n K) :
    (onSegment a b f).totalDegree ≤ f.totalDegree :=
  affine_degree _ _ (ray_degree a b)

theorem eval_segment (a b : Fin n → K) (f : Poly n K) (v : Fin 1 → K) :
    eval v (onSegment a b f) = eval (segment a b (v 0)) f := by
  unfold onSegment
  rw [eval_substitution]
  apply congrArg (fun x => eval x f)
  funext i
  simp [ray,segment]

theorem segment_nonzero {a b : Fin n → K} {f : Poly n K} {t : K}
    (h : eval (segment a b t) f ≠ 0) : onSegment a b f ≠ 0 := by
  intro hz
  apply h
  rw [← show eval (fun _ => t) (onSegment a b f) = _ from eval_segment a b f (fun _ => t),
    hz,map_zero]

theorem segment_hit {a b : Fin n → K} {H : Poly n K} (ha : eval a H ≠ 0)
    {p : I → (Fin n → K) → Prop} (hp : guarded D p) (hb : ∀ i, p i b)
    (hg : H.totalDegree + Fintype.card I * D < G.card) :
    ∃ t ∈ G, eval (segment a b t) H ≠ 0 ∧ ∀ i, p i (segment a b t) := by
  choose f hf hd he using fun i => hp i b (hb i)
  have hn : ∀ i, onSegment a b (f i) ≠ 0 := by
    intro i
    apply segment_nonzero (t := 1)
    rw [segment_one]
    exact hf i
  have hm : onSegment a b H ≠ 0 := by
    apply segment_nonzero (t := 0)
    rwa [segment_zero]
  have hl : (onSegment a b H).totalDegree + ∑ i, (onSegment a b (f i)).totalDegree < G.card := by
    apply lt_of_le_of_lt _ hg
    apply Nat.add_le_add (segment_degree _ _ _)
    apply (Finset.sum_le_sum (fun i _ => (segment_degree a b (f i)).trans (hd i))).trans
    simp
  obtain ⟨v,hv,h1,h2⟩ := hit_with (fun i => onSegment a b (f i)) (onSegment a b H) hn hm G hl
  rw [eval_segment] at h1
  refine ⟨v 0,hv 0,h1,?_⟩
  intro i
  apply he
  rw [← eval_segment]
  exact h2 i

end WSlope.Param.Init

end

/-!
# Numerical certification and actual order bounds

The regularity test inspects only the known slice. Its rank check is the
finite search over coefficient minors used by the line solver. Universal
lower bounds specialize at every numerical point, and the given search
cutoff applies separately to each common group.
-/

noncomputable section
namespace WSlope.Param.Init
open Global MvPolynomial
variable {P s d : Nat} {K μ ι σ : Type} [Field K]
variable {sys : System s d ι K} {ord : ι → Nat}

section Check
end Check

theorem center_polynomial (B : Slice P σ K) (f : Test σ K) :
    evalSlice P (fullSlice B (fun _ => 0)) f = atCenter B f := by
  let H : Table P 0 (σ → K) := fun _ _ => 0
  rw [← center_exactTable B H,no_tail,center_table]

theorem lower_unscale {σ : Type} {f : ι → Test σ K} {B : Slice P σ K}
    (ht : ∀ i, ∃ n, Equivariant (f i) n) {c : K} (hc : c ≠ 0)
    (hl : LowerAt (dilateSlice c B) f ord) : LowerAt B f ord := by
  intro i k hk
  obtain ⟨n,hn⟩ := ht i
  have he := dilate_reduced c B f (fun _ => k) i hn
  change dilate c ((atCenter _ _).coeff k) = _ * (atCenter _ _).coeff k at he
  rw [hl i k hk,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hc))

variable [Fintype μ] [DecidableEq μ] {A : Full P d μ K} {e : Block s μ}

theorem center_lower (h : UniversalLower A e sys.tests ord) (x : μ → K) :
    LowerAt (centerPart e (observe s (moved A x))) sys.tests ord := by
  intro i k hk
  have hh : lead A e sys.tests (fun _ => k) i = 0 := h i k hk
  have hm := congrArg (MvPolynomial.map (MvPolynomial.eval x)) hh
  rw [map_zero] at hm
  change mapTests (MvPolynomial.eval x) (lead A e sys.tests (fun _ => k)) i = 0 at hm
  rw [lead_eval] at hm
  exact hm

theorem order_limit (h : CertifiedAt sys A e ord)
    (hb : ∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B)
    (i : ι) : ord i ≤ sys.bound := by
  obtain ⟨D,hD,hd⟩ := hb
  obtain ⟨j,hj,hn⟩ := h.attained i
  have hf : sys.tests j ≠ 0 := by
    intro hz
    apply hn
    simp [knownReduced,atCenter,hz]
  have hl := center_lower (sys := sys) h.lower 0
  rw [moved_zero] at hl
  rw [← h.common i j hj]
  apply le_trans _ hD
  apply order_bound P (fullSlice (centerPart e (observe s A)) (fun _ => 0))
    (sys.tests j) (ord j) D hf (hd j)
  intro k hk
  rw [center_polynomial]
  exact hl j k hk

end WSlope.Param.Init

end

/-!
# A finite list of probes obeying a global polynomial condition

First find a sparse point witnessing the local predicate. Intersect its
guard and the global condition on the line from a known global point.
The whole list is determined before either polynomial is inspected.
-/

noncomputable section
namespace WSlope.Param.Init
open MvPolynomial WScaling.Polynomial
variable {n D : Nat} {K : Type} [Field K] {G : Finset K}

abbrev LineProbe (n D : Nat) (G : Finset K) := Probe n D G × ↥G

def onLine (a : Fin n → K) (z : LineProbe n D G) := segment a (point z.1) z.2.val

theorem line_witness {a : Fin n → K} {H : Poly n K} (ha : eval a H ≠ 0)
    {p : (Fin n → K) → Prop}
    (hp : ∀ x, p x → GuardAt x p D) (hw : ∃ x, p x)
    (hg : H.totalDegree + D < G.card) :
    ∃ z : LineProbe n D G, eval (onLine a z) H ≠ 0 ∧ p (onLine a z) := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨f,hf,hd,he⟩ := hp x hx
  have hn : f ≠ 0 := by intro h; exact hf (by rw [h,map_zero])
  obtain ⟨z,hz⟩ := sparse_hit f hn hd ((Nat.le_add_left _ _).trans_lt hg)
  have h1 : guarded D (fun _ : Unit => p) := fun _ => hp
  have h2 : H.totalDegree + Fintype.card Unit * D < G.card := by simpa using hg
  obtain ⟨t,ht,hu,hr⟩ := segment_hit ha h1 (b := point z) (fun _ => he _ hz) h2
  exact ⟨(z,⟨t,ht⟩),hu,hr ()⟩

end WSlope.Param.Init

end

/-!
# Matrix specialization of the finite search

The determinant of a generic matrix is used to prove the degree bound.
The search itself uses the determinant of a numerical matrix. The identity
matrix supplies the known invertible endpoint of every line.
-/

noncomputable section
namespace WSlope.Param.Init

open Global MvPolynomial WScaling.Polynomial
variable {I K : Type} [Field K] {N D : Nat} {G : Finset K}

abbrev Frame (N : Nat) (K : Type) := Fin (N*N) → K
def origin (N : Nat) (K : Type) [Field K] : Frame N K :=
  WScaling.Polynomial.pack (1 : Square N K)
def detPoly (N : Nat) (K : Type) [Field K] : Poly (N*N) K := (genericMatrix N N K).det

theorem det_at (x : Frame N K) : eval x (detPoly N K) = (WScaling.Polynomial.unpack x).det := by
  rw [detPoly,WScaling.Polynomial.eval_det,variables_eval]

theorem det_origin (N : Nat) (K : Type) [Field K] : eval (origin N K) (detPoly N K) ≠ 0 := by
  rw [det_at,origin,unpack_pack,Matrix.det_one]
  exact one_ne_zero

theorem det_bound (N : Nat) (K : Type) [Field K] : (detPoly N K).totalDegree ≤ N :=
  variables_degree.det

theorem frame_witness {p : Frame N K → Prop}
    (hp : ∀ x, p x → GuardAt x p D) (hw : ∃ x, p x) (hg : N+D < G.card) :
    ∃ z : LineProbe (N*N) D G, (WScaling.Polynomial.unpack (onLine (origin N K) z)).det ≠ 0 ∧
      p (onLine (origin N K) z) := by
  obtain ⟨z,hn,h⟩ := line_witness (det_origin N K) hp hw
    ((Nat.add_le_add_right (det_bound N K) D).trans_lt hg)
  rw [det_at] at hn
  exact ⟨z,hn,h⟩

end WSlope.Param.Init

end

/-!
# Compact numerical tests on full candidate inverses

A numerical candidate may be singular while coordinates are being fixed.
Regularity is defined directly on its compact response and has a local
guard everywhere. Once the matrix is invertible, a genuine pencil center
realizes it and hence inherits all universal lower bounds.
-/

noncomputable section
namespace WSlope.Param.Init
open Global MvPolynomial WScaling.Polynomial
variable {s d m P N : Nat} {K ι : Type} [Field K]
variable {M : Square N K} {A : Fin m → Square N K}
variable {sys : System s d ι K} {ord : ι → Nat}

abbrev U (x : Frame N K) : Square N K := WScaling.Polynomial.unpack x

def frameSlice {B : Fin m → Square N K} (L : Blocks B s d)
    (P : Nat) (e : Block s (Fin m)) (x : Frame N K) :=
  evaluateParam P s d (L.params e (U x))

theorem frame_guard [Fintype ι] {B : Fin m → Square N K} (L : Blocks B s d)
    (P : Nat) (e : Block s (Fin m)) (x : Frame N K)
    (h : Regular sys ord (frameSlice L P e x)) :
    GuardAt x (fun y => Regular sys ord (frameSlice L P e y)) (guardCost (1+s*d) sys) := by
  obtain ⟨f,hf,hd,he⟩ := compact_guard sys ord _ h
  let F := WScaling.Polynomial.response (genericMatrix N N K) (packLeft (L.V e)) (packRight (L.U e)) f
  have hh (y : Frame N K) : eval y F = eval (L.params e (U y)) f := by
    rw [show F = WScaling.Polynomial.response _ _ _ _ from rfl,response_eval,variables_eval]
    rfl
  exact ⟨F,by rw [hh]; exact hf,(response_degree _ variables_degree _ _ _).trans hd,
    fun y hy => he _ (by rwa [← hh])⟩

def center (m : Nat) (M : Square N K) (x : Frame N K) : Fin (m+N*N) → K :=
  freeValues m M (U x)⁻¹

theorem center_zero (m : Nat) (M : Square N K) (x : Frame N K) (i : Fin m) :
    center m M x (Fin.castAdd (N*N) i) = 0 := by simp [center,freeValues,appendFun]

theorem center_det (M : Square N K) (A : Fin m → Square N K) {x : Frame N K}
    (hx : (U x).det ≠ 0) :
    (WScaling.Polynomial.affine M (augment A) (center m M x)).det ≠ 0 := by
  rw [WScaling.Polynomial.affine,center,free_specialize]
  exact left_ne_zero_of_mul ((Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr hx)).trans_ne
    one_ne_zero)

theorem center_inverse (M : Square N K) (A : Fin m → Square N K) {x : Frame N K}
    (hx : (U x).det ≠ 0) :
    inversePoint M (augment A) (center m M x) = U x := by
  rw [inversePoint,WScaling.Polynomial.affine,center,free_specialize,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx)]

variable {L : Blocks (augment A) s d} {e : Block s (Fin (m+N*N))} {c : Fin (m+N*N) → K}

theorem frame_regular (L : Blocks (augment A) s d)
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (hc : (WScaling.Polynomial.affine M (augment A) c).det ≠ 0)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord) :
    ∃ x, Regular sys ord (frameSlice L P e x) := by
  refine ⟨WScaling.Polynomial.pack (inversePoint M (augment A) c),?_⟩
  rw [frameSlice,U,unpack_pack]
  exact L.regular ht hc h

theorem frame_lower (L : Blocks (augment A) s d)
    (ha : ∀ i, (augment A i).rank ≤ d) (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    {x : Frame N K} (hx : (U x).det ≠ 0) :
    LowerAt (frameSlice L P e x) sys.tests ord := by
  rw [← moved_start _ _ ha] at h
  have hh := h.lower.moved (-c)
  rw [moved_compose,neg_add_cancel,moved_zero] at hh
  have hl := center_lower (sys := sys) hh (center m M x)
  have hd := center_det M A hx
  rw [moved_start _ _ ha,L.slice P e _ _ hd,center_inverse M A hx] at hl
  exact lower_unscale ht hd hl

theorem frame_certified (ha : ∀ i, (augment A i).rank ≤ d)
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    {x : Frame N K} (hx : (U x).det ≠ 0)
    (hr : Regular sys ord (frameSlice L P e x)) :
    CertifiedAt sys (startTable P d M (augment A) (center m M x)) e ord := by
  apply L.certified ha ht h (center_det M A hx)
  rw [center_inverse _ _ hx]
  exact hr

end WSlope.Param.Init

end

/-!
# Recovering every initial order independently of a reference point

The candidate list comprises lines from the identity to bounded-support
grid matrices. Keep only invertible matrices when measuring orders.
Every candidate is a genuine inverse, so a term below the global order
is impossible. A sparse witness guarantees attainment of that order.
-/

noncomputable section
namespace WSlope.Param.Init
open Global MvPolynomial WScaling.Polynomial
variable {s d m P N : Nat} {K ι : Type} [Field K] [Fintype ι]
variable {M : Square N K} {A : Fin m → Square N K}
variable {sys : System s d ι K} {ord : ι → Nat}
variable {e : Block s (Fin (m+N*N))} {c : Fin (m+N*N) → K} {G : Finset K}

def cap (sys : System s d ι K) := guardCost (1+s*d) sys

theorem witness_regular (L : Blocks (augment A) s d)
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (hc : (WScaling.Polynomial.affine M (augment A) c).det ≠ 0)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    (hg : N + cap sys < G.card) :
    ∃ z : LineProbe (N*N) (cap sys) G,
      (U (onLine (origin N K) z)).det ≠ 0 ∧
      Regular sys ord (frameSlice L P e (onLine (origin N K) z)) :=
  frame_witness (frame_guard L P e) (frame_regular L ht hc h) hg

variable [DecidableEq K]

def visible (G : Finset K) (L : Blocks (augment A) s d) (P : Nat)
    (sys : System s d ι K) (e : Block s (Fin (m+N*N))) (i : ι) (k : Nat) : Bool :=
  decide (∃ z : LineProbe (N*N) (cap sys) G,
    (U (onLine (origin N K) z)).det ≠ 0 ∧
    occupied (frameSlice L P e (onLine (origin N K) z)) sys.tests sys.peers i k = true)

def read (G : Finset K) (L : Blocks (augment A) s d) (P : Nat)
    (sys : System s d ι K) (e : Block s (Fin (m+N*N))) (i : ι) : Nat :=
  ((List.range (sys.bound+1)).find? (visible G L P sys e i)).getD (sys.bound+1)

theorem visible_at (L : Blocks (augment A) s d)
    (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (hc : (WScaling.Polynomial.affine M (augment A) c).det ≠ 0)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    (hg : N + cap sys < G.card) (i : ι) :
    visible G L P sys e i (ord i) = true := by
  obtain ⟨z,hz,hr⟩ := witness_regular L ht hc h hg
  obtain ⟨j,hj,hn⟩ := hr.attained i
  apply decide_eq_true
  refine ⟨z,hz,List.any_eq_true.mpr ⟨j,hj,decide_eq_true ?_⟩⟩
  rw [← h.common i j hj]
  exact hn

theorem before_order (L : Blocks (augment A) s d)
    (ha : ∀ i, (augment A i).rank ≤ d) (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    (i : ι) (k : Nat) (hk : k < ord i) :
    visible G L P sys e i k ≠ true := by
  intro hh
  unfold visible at hh
  obtain ⟨z,hz,hv⟩ := of_decide_eq_true hh
  obtain ⟨j,hj,hn⟩ := List.any_eq_true.mp hv
  have hl := frame_lower L ha ht h hz
  exact (of_decide_eq_true hn) (hl j k (by rwa [h.common i j hj]))

theorem read_eq (L : Blocks (augment A) s d)
    (ha : ∀ i, (augment A i).rank ≤ d) (ht : ∀ i, ∃ n, Equivariant (sys.tests i) n)
    (hc : (WScaling.Polynomial.affine M (augment A) c).det ≠ 0)
    (h : CertifiedAt sys (startTable P d M (augment A) c) e ord)
    (hb : ∃ B : Nat, B * P ≤ sys.bound ∧ ∀ a, ∀ m ∈ (sys.tests a).support, mass m ≤ B)
    (hg : N + cap sys < G.card) :
    read G L P sys e = ord := by
  funext i
  unfold read
  rw [first_true (order_limit h hb i) (visible_at L ht hc h hg i)
    (before_order L ha ht h i)]
  rfl

end WSlope.Param.Init

end

/-!
# Choosing a common initial center by numerical probes

The choice function uses the blocks, equations, grid and numerical
pencil. It has no reference center or symbolic guard polynomial as an
input. A reference satisfying the full chart theorem is used in the
proof of correctness and can be chosen separately for that proof.
-/

noncomputable section
namespace WSlope.Param.Init
open Global MvPolynomial WScaling.Polynomial
variable {s d m P N : Nat} {K ι : Type} [Field K] [Fintype ι]
variable [DecidableEq K] [DecidableEq ι]
variable {M : Square N K} {A : Fin m → Square N K}
variable {sys : System s d ι K} {c : Fin (m+N*N) → K} {G : Finset K}

abbrev Labels (s m N : Nat) := Block s (Fin (m+N*N))

structure Success (M : Square N K) (A : Fin m → Square N K)
    (sys : System s d ι K) (P : Nat) (y : Fin (m+N*N) → K) : Prop where
  zero : ∀ i : Fin m, y (Fin.castAdd (N*N) i) = 0
  unit : (WScaling.Polynomial.affine M (augment A) y).det ≠ 0
  certified : Certified sys (startTable P d M (augment A) y)

end WSlope.Param.Init

end

/-!
# Integral rescaling of time in a stored slice

Inserting zero coefficients at all levels outside the multiples of q
amounts to t ↦ t^q, with the noise precision scaled by the same factor.
Consequently all normalized numerical responses are unchanged at the
multiplied orders, including over fields of characteristic dividing q.
-/

noncomputable section
namespace WSlope.Param

open Global Polynomial

variable {P Q p q : Nat} {σ ι K L E F : Type} [CommRing K] [CommRing L]

structure Stretched (q : Nat) {E : Type} [Zero E] (B : Fin P → E) (D : Fin Q → E) : Prop where
  length : Q = P*q
  exact : ∀ i j, j.val = i.val*q → D j = B i
  rest : ∀ j, ¬ q ∣ j.val → D j = 0

theorem Stretched.map [Zero E] [Zero F] {B : Fin P → E} {D : Fin Q → E}
    (h : Stretched q B D) (f : E → F) (hf : f 0 = 0) :
    Stretched q (f ∘ B) (f ∘ D) := by
  refine ⟨h.length, fun i j he => congrArg f (h.exact i j he),?_⟩
  intro j hj
  rw [Function.comp_apply, h.rest j hj, hf]

def bodyPoly (B : Slice P σ K) (i : σ) : Curve σ K :=
  ∑ b, C (MvPolynomial.C (B b i)) * X ^ b.val

theorem body_coeff (B : Slice P σ K) (i : σ) (j : Nat) :
    (bodyPoly B i).coeff j = if hj : j < P then MvPolynomial.C (B ⟨j,hj⟩ i) else 0 := by
  rw [bodyPoly,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨j,h⟩ : Fin P)]
    · simp
    · intro k _ hk
      exact if_neg (fun e => hk (Fin.ext e.symm))
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (by omega)

variable {B : Slice P σ K} {D : Slice Q σ K}

theorem Stretched.body (h : Stretched q B D) (hq : 0 < q) (i : σ) :
    bodyPoly D i = expand _ q (bodyPoly B i) := by
  apply Polynomial.ext
  intro j
  rw [body_coeff,coeff_expand hq,body_coeff]
  have hj : j/q < P ↔ j < Q := by rw [Nat.div_lt_iff_lt_mul hq,h.length]
  by_cases ht : j < Q
  · rw [dif_pos ht,dif_pos (hj.mpr ht)]
    split
    · rename_i hd
      rw [h.exact ⟨j/q,hj.mpr ht⟩ ⟨j,ht⟩ (Nat.div_mul_cancel hd).symm]
    · rename_i hd
      rw [h.rest ⟨j,ht⟩ hd]
      simp
  · rw [dif_neg ht,dif_neg (mt hj.mp ht)]
    simp

theorem Stretched.input (h : Stretched q B D) (hq : 0 < q) (i : σ) :
    centerInput D i = expand _ q (centerInput B i) := by
  change bodyPoly D i + X^Q * C (MvPolynomial.X i) =
    expand _ q (bodyPoly B i + X^P * C (MvPolynomial.X i))
  have he : (X : Curve σ K)^Q = (X^q)^P := by rw [h.length,Nat.mul_comm,pow_mul]
  rw [h.body hq,map_add,map_mul,map_pow,expand_C,expand_X,he]

theorem Stretched.center (h : Stretched q B D) (hq : 0 < q) (f : Test σ K) :
    atCenter D f = expand _ q (atCenter B f) := by
  let φ := (expand (Test σ K) q).toRingHom
  have hc : φ.comp (C.comp MvPolynomial.C) = C.comp MvPolynomial.C :=
    RingHom.ext fun _ => expand_C _ _
  change atCenter D f = φ (atCenter B f)
  rw [atCenter,atCenter,MvPolynomial.map_eval₂Hom,hc]
  exact MvPolynomial.eval₂Hom_congr rfl (funext (h.input hq)) rfl

theorem Stretched.lower (h : Stretched q B D) (hq : 0 < q) {f : ι → Test σ K}
    {ord : ι → Nat} (hl : LowerAt B f ord) :
    LowerAt D f (fun i => ord i*q) := by
  intro i k hk
  rw [h.center hq,coeff_expand hq,hl i _ ((Nat.div_lt_iff_lt_mul hq).mpr hk)]
  simp

theorem Stretched.response (h : Stretched q B D) (hq : 0 < q) (f : ι → Test σ K)
    (ord : ι → Nat) :
    knownReduced D f (fun i => ord i*q) = knownReduced B f ord := by
  funext i
  rw [knownReduced,knownReduced,h.center hq,coeff_expand_mul hq]

end WSlope.Param

end

/-!
# Rescaling an entire certified chart

Internal translation, projection to any local block, and the generic
displacement commute with stretching of time. The full family of
universal lower bounds and numerical response conditions is preserved.
-/

noncomputable section
namespace WSlope.Param

open Global MvPolynomial
variable {P Q q s d : Nat} {μ ι K : Type} [Fintype μ] [DecidableEq μ]

section Ring
variable [CommRing K] {A : Full P d μ K} {B : Full Q d μ K}

omit [DecidableEq μ] in
theorem Stretched.table {F : Fin P → MvPolynomial μ K} {G : Fin Q → MvPolynomial μ K}
    (h : Stretched q F G) (d : Nat) (c : μ → K) :
    Stretched q (coefficients d c F) (coefficients d c G) := by
  apply h.map (fun p a => coeff (box μ d a) (WeightedCube.shift c p))
  funext a
  rw [map_zero,coeff_zero]
  rfl

theorem Stretched.block (h : Stretched q A B) (e : Block s μ) :
    Stretched q (centerPart e (observe s A)) (centerPart e (observe s B)) :=
  h.map (fun u a => u (insertLocal e a)) rfl

theorem Stretched.formal (h : Stretched q A B) :
    Stretched q (genericTable A) (genericTable B) := by
  apply h.map (fun u => translateVec (box μ d) X (C ∘ u))
  funext a
  simp [translateVec,transformVec]

theorem Stretched.universal (h : Stretched q A B) (hq : 0 < q)
    {e : Block s μ} {tests : ι → Test (Local s d) K} {ord : ι → Nat}
    (hl : UniversalLower A e tests ord) :
    UniversalLower B e tests (fun i => ord i*q) :=
  (h.formal.block e).lower hq hl

end Ring

variable [Field K] {A : Full P d μ K} {B : Full Q d μ K}

theorem Stretched.certified_at (h : Stretched q A B) (hq : 0 < q)
    {sys : System s d ι K} {e : Block s μ} {ord : ι → Nat}
    (hc : CertifiedAt sys A e ord) :
    CertifiedAt sys B e (fun i => ord i*q) := by
  refine ⟨h.universal hq hc.lower,fun i j hj => congrArg (·*q) (hc.common i j hj),?_,?_⟩
  · rw [(h.block e).response hq]
    exact hc.attained
  · rw [(h.block e).response hq]
    exact hc.good

theorem Stretched.certified [Fintype ι] (h : Stretched q A B) (hq : 0 < q)
    {f : ι → Test (Local s d) K} (hc : Certified (canonical P f) A) :
    Certified (canonical Q f) B := by
  refine ⟨⟨testDegree (Raw.boxTests f),le_rfl,testDegree_bound _⟩,?_⟩
  intro e
  obtain ⟨ord,ho⟩ := hc.2 e
  have hh := h.certified_at hq ho
  exact ⟨_,hh.lower,hh.common,hh.attained,hh.good⟩

end WSlope.Param

end

/-!
# The initial chart works at all positive precisions

The initial table has no time dependence. A single numerical search with
precision one certifies every positive precision. Binary doubling of an
arbitrary current state preserves certification at the doubled precision.
-/

noncomputable section
namespace WSlope.Param

open Global MvPolynomial WScaling WScaling.Polynomial WScaling.Interface

variable {P s d n m N : Nat} {ι K : Type} [Field K] [Fintype ι]

theorem constant_stretch (F : Poly n K) (P : Nat) :
    Stretched P (current F (fun _ => 0) 0 1) (current F (fun _ => 0) 0 P) := by
  refine ⟨(one_mul _).symm,?_,?_⟩
  · intro i j hij
    have hi : i.val = 0 := by omega
    rw [current_zero,current_zero,hij,hi,zero_mul]
  · intro j hj
    have hz : j.val ≠ 0 := fun h => hj (by rw [h]; exact dvd_zero _)
    rw [current_zero,if_neg hz]

end WSlope.Param

end
