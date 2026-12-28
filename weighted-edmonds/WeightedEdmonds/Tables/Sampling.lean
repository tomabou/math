import WeightedEdmonds.Tables.Reconstruction

/-! Determining the initial orders without a reference center. -/
noncomputable section
namespace UCost.Initial
open WSlope WSlope.Global WSlope.Param WSlope.Param.Init WSlope.LocalEval UCost.Local
open WScaling.Polynomial

variable {Ω : Spec} {X Y ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n m L : X → ℕ} {s d : ℕ}
    {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))} {sys : (v : Ω.I) → System s d ι (Ω.k v)}

structure Trial [Fintype ι] (E : Env Ω χ) (A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x)))
    (sys : (v : Ω.I) → System s d ι (Ω.k v)) : Prop where
  labels : N E n
  order : N E m
  base : Coefficients E A
  rank : ∀ x i, (A x i).rank ≤ d
  laws : ∀ i, Law E (fun v => (sys v).tests i)
  peers : ∃ q, ∀ v, (sys v).peers = q
  degree : ∃ D, ∀ v, testDegree (sys v).tests = D
  bound : ∃ b, ∀ v, (sys v).bound = b
  limit : ∃ a, ∀ v, cap (sys v) = a

variable [Fintype ι]

theorem Trial.comp (h : Trial E A sys) (g : From E φ D) :
    Trial D (fun y => A (φ y)) sys :=
  ⟨h.labels.comp g,h.order.comp g,(fun e => h.base (g.trans e)),fun y => h.rank (φ y),
    (fun i => (h.laws i).comp g),h.peers,h.degree,h.bound,h.limit⟩

theorem Trial.rules (h : Trial E A sys) : ∃ ℓ, Rules E (fun v => (sys v).tests) ℓ := by
  obtain ⟨D,hD⟩ := h.degree
  exact ⟨D,h.laws,fun v i m hm => (testDegree_bound _ i m hm).trans_eq (hD v)⟩

variable [∀ v, DecidableEq (Ω.k v)] {e : (x : X) → Block s (Fin (n x))}
    {S : (x : X) → Slice 1 (WSlope.Global.Local s d) (Ω.k (χ x))}

theorem Trial.occupiedCost (h : Trial E A sys) (hs : Center E S)
    {r : X → ℕ} (hr : N E r) (i : ι) :
    B E (fun x => occupied (S x) (sys (χ x)).tests (sys (χ x)).peers i (r x) = true) := by
  obtain ⟨q,hq⟩ := h.peers
  obtain ⟨ℓ,H⟩ := h.rules
  simp only [hq,occupied,List.any_eq_true,decide_eq_true_eq]
  apply B.ex_const
  intro j
  apply (B.const (j ∈ q i)).and
  simp only [center_nonzero (H.degree _ j)]
  apply B.ex_const
  exact fun _ => (centerCost (.const 1) hs (h.laws j) hr _).ne F.zero

variable {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))}
    {T : (x : X) → Blocks (augment (A x)) s d}
    {e : (x : X) → Labels s (n x) (m x)}

theorem Trial.visibleCost (h : Trial E (fun x => augment (A x)) sys)
    (hL : N E L) (hm : N E m) (he : Sparse.Frame E e)
    (T : (x : X) → Blocks (augment (A x)) s d) {r : X → ℕ} (hr : N E r) (i : ι) :
    B E (fun x => visible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (T x) 1 (sys (χ x)) (e x) i (r x) = true) := by
  obtain ⟨a,ha⟩ := h.limit
  simp only [visible,decide_eq_true_eq]
  refine (lineEx (a := a) (hm.mul hm) hL (x := fun x => Init.origin (m x) (Ω.k (χ x))) (originRead hm)
    (p := fun x y => (U y).det ≠ 0 ∧
      occupied (frameSlice (T x) 1 (e x) y) (sys (χ x)).tests (sys (χ x)).peers i (r x) = true) ?_).congr (fun x => ?_)
  swap
  · dsimp only
    rw [ha]
  intro Y φ D g u hu
  apply (Mat.det (A := fun y => U (u y))
    (frameRead (w := u) (hm.comp g) hu) (hm.comp g)).ne F.zero |>.and
  have ht := h.comp g
  exact ht.occupiedCost (frameCost (A := fun y => augment (A (φ y))) (w := u)
    ht.labels ht.order ht.base ht.rank (e := fun y => e (φ y)) (he.comp g)
    (fun y => T (φ y)) hu) (hr.comp g) i

theorem Trial.readCost (h : Trial E (fun x => augment (A x)) sys)
    (hL : N E L) (hm : N E m) (he : Sparse.Frame E e)
    (T : (x : X) → Blocks (augment (A x)) s d) (i : ι) :
    N E (fun x => Init.read (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (T x) 1 (sys (χ x)) (e x) i) := by
  obtain ⟨b,hb⟩ := h.bound
  simp only [Init.read,← firstList,hb]
  apply N.first (.const _)
  intro Y φ D g r hr
  exact Trial.visibleCost (A := fun y => A (φ y)) (h.comp g) (hL.comp g)
    (hm.comp g) (e := fun y => e (φ y)) (he.comp g) (fun y => T (φ y)) hr i

end UCost.Initial

end

/-! Numerical regularity, expressed as a uniform block predicate. -/
noncomputable section
namespace UCost.Initial
open WSlope WSlope.Global WSlope.Param WSlope.Param.Init WSlope.LocalEval UCost.Local
open WScaling.Polynomial

variable {Ω : Spec} {X Y ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n m L : X → ℕ} {s d : ℕ}
    {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))} {sys : (v : Ω.I) → System s d ι (Ω.k v)}

structure Conditions (E : Env Ω χ)
    (p : (x : X) → Block s (Fin (n x)) → (Fin (m x) → Ω.k (χ x)) → Prop) : Prop where
  test : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ e : (y : Y) → Block s (Fin (n (φ y))), Sparse.Frame D e →
    ∀ v : (y : Y) → Fin (m (φ y)) → Ω.k (χ (φ y)), RCost.Center D v →
      B D (fun y => p (φ y) (e y) (v y))

theorem Conditions.comp {p : (x : X) → Block s (Fin (n x)) → (Fin (m x) → Ω.k (χ x)) → Prop}
    (h : Conditions E p) (g : From E φ D) :
    Conditions D (fun y => p (φ y)) := ⟨fun e => h.test (g.trans e)⟩

variable [Fintype ι] [DecidableEq ι] [∀ v, DecidableEq (Ω.k v)]

omit [∀ v, DecidableEq (Ω.k v)] in
theorem Trial.regularCost (h : Trial E A sys)
    {S : (x : X) → Slice 1 (WSlope.Global.Local s d) (Ω.k (χ x))} (hs : Center E S)
    {r : X → ι → ℕ} (hr : ∀ i, N E (fun x => r x i)) :
    B E (fun x => Regular (sys (χ x)) (r x) (S x)) := by
  obtain ⟨q,hq⟩ := h.peers
  obtain ⟨ℓ,H⟩ := h.rules
  apply B.congr (p := fun x =>
    (∀ i, ∃ j ∈ (sys (χ x)).peers i, knownReduced (S x) (sys (χ x)).tests (r x) j ≠ 0) ∧
    Good (Known s d) (knownReduced (S x) (sys (χ x)).tests (r x)))
  · apply B.and _ (goodCost (Known s d) (.const 1) hs H hr)
    simp only [hq]
    apply B.all_const
    intro i
    apply B.ex_const
    intro j
    apply (B.const (j ∈ q i)).and
    simp only [knownReduced,center_nonzero (H.degree _ j)]
    apply B.ex_const
    exact fun _ => (centerCost (.const 1) hs (h.laws j) (hr j) _).ne F.zero
  · exact fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.attained,a.good⟩⟩

theorem Trial.conditions (h : Trial E (fun x => augment (A x)) sys)
    (hL : N E L) (T : (x : X) → Blocks (augment (A x)) s d) :
    Conditions E (fun x e u =>
      Regular (sys (χ x)) (Init.read (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (T x) 1 (sys (χ x)) e) (frameSlice (T x) 1 e u)) := by
  constructor
  intro Y φ D g e he u hu
  have hh := h.comp g
  apply hh.regularCost (frameCost (A := fun y => augment (A (φ y))) (w := u)
    hh.labels hh.order hh.base hh.rank (e := e) he (fun y => T (φ y)) hu)
  exact Trial.readCost (A := fun y => A (φ y)) hh (hL.comp g) hh.order he
    (fun y => T (φ y))

end UCost.Initial

end

/-!
Fix one scalar coordinate at a time. Feasibility of every remaining
condition is read by bounded-support probes. The surviving prefix always
has the same height bound, including in positive characteristic.
-/
noncomputable section
namespace UCost.Initial
open WSlope.Global WSlope.Param.Init UCost.Local

export Cost.Initial (doneSet done_zero done_succ done_all)

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n m r L : X → ℕ} {s a : ℕ}
    {p : (x : X) → Block s (Fin (n x)) → (Fin (m x) → Ω.k (χ x)) → Prop}
    {v w : (x : X) → Fin (m x) → Ω.k (χ x)}

theorem combineCost (hr : N E r) (hv : RCost.Center E v) (hw : RCost.Center E w) :
    RCost.Center E (fun x => combine (doneSet (m x) (r x)) (v x) (w x)) := by
  intro Y φ D g i hi
  simp only [combine,doneSet,Finset.mem_filter,Finset.mem_univ,true_and]
  exact F.branch (hi.lt (hr.comp g)) (hv g i hi) (hw g i hi)

theorem replaceCost {j : (x : X) → Fin (m x)} (hj : N E (fun x => (j x).val))
    (hv : RCost.Center E v) {t : (x : X) → Ω.k (χ x)} (ht : F E t) :
    RCost.Center E (fun x => replace (v x) (j x) (t x)) := by
  intro Y φ D g i hi
  simp only [replace,Fin.ext_iff]
  exact F.branch (hi.eq (hj.comp g)) (ht.comp g) (hv g i hi)

theorem Conditions.allCost (h : Conditions E p) (hn : N E n) (hv : RCost.Center E v) :
    B E (fun x => ∀ i, p x i (v x)) := by
  apply Sparse.framesAll hn
  intro Y φ D g e he
  exact h.test g e he (fun y => v (φ y)) (hv.comp g)

theorem Conditions.feasibleCost (h : Conditions E p) (hn : N E n) (hm : N E m)
    (hL : N E L) (hr : N E r) (hv : RCost.Center E v) :
    B E (fun x => feasible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) a (p x) (doneSet (m x) (r x)) (v x)) := by
  unfold feasible
  apply Sparse.framesAll hn
  intro Y φ D g e he
  apply probeEx (hm.comp g) (hL.comp g)
    (p := fun y u => p (φ y) (e y) (combine (doneSet (m (φ y)) (r (φ y))) (v (φ y)) u))
  intro Z τ U f w hw
  exact h.test (g.trans f) (fun z => e (τ z)) (he.comp f) _
    (combineCost (v := fun z => v (φ (τ z))) (w := w) (hr.comp (g.trans f))
      (hv.comp (g.trans f)) hw)

theorem Conditions.next (h : Conditions E p) (hn : N E n) (hm : N E m)
    (hL : N E L) (hv : RCost.Center E v) (j : (x : X) → Fin (m x))
    (hj : N E (fun x => (j x).val)) (hp : ∀ x, guarded a (p x))
    (hg : ∀ x, a < L x) (hs : ∀ x, Fintype.card (Block s (Fin (n x))) * a < L x)
    (hw : ∀ x, feasible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) a (p x) (doneSet (m x) (j x).val) (v x)) :
    ∃ t : (x : X) → Ω.k (χ x), F E t ∧ (∀ x, t x ∈ points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) ∧ ∀ x,
      feasible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) a (p x) (doneSet (m x) ((j x).val+1))
        (replace (v x) (j x) (t x)) := by
  apply pickGrid hL (p := fun x t => feasible (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) a (p x)
    (doneSet (m x) ((j x).val+1)) (replace (v x) (j x) t))
  · intro Y φ D g t ht
    exact (h.comp g).feasibleCost (v := fun y => replace (v (φ y)) (j (φ y)) (t y))
      (hn.comp g) (hm.comp g) (hL.comp g) ((hj.comp g).add (.const 1))
      (replaceCost (j := fun y => j (φ y)) (v := fun y => v (φ y)) (hj.comp g) (hv.comp g) ht)
  · intro x
    rw [done_succ]
    exact feasible_step (hp x) (by rw [size]; exact hg x) (by rw [size]; exact hs x)
      (hw x) (j x)

end UCost.Initial

end

/-! Charged execution of all coordinate restrictions for the initial chart. -/
noncomputable section
namespace UCost.Initial
open WSlope.Global WSlope.Param.Init UCost.Local

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n m L : X → ℕ} {s a : ℕ}
    {p : (x : X) → Block s (Fin (n x)) → (Fin (m x) → Ω.k (χ x)) → Prop}

export Cost.Initial (packed partialState)

theorem unpackRead (hL : N E L) {v : (x : X) → Fin (m x) → Ω.k (χ x)}
    (hp : P E (fun x => packed (Ω.H (χ x)) (v x))) (hh : ∀ x i, hgt (Ω.H (χ x)) (v x i) ≤ L x + 2) :
    RCost.Center E v := by
  intro Y φ D g i hi
  unfold packed at hp
  exact ⟨hp.get_comp g i hi, ((hL.comp g).small.bits.add (.const 2)).mono fun _ => hh _ _⟩

theorem Conditions.greedy (h : Conditions E p)
    (hn : N E n) (hm : N E m) (hL : N E L)
    (hp : ∀ x, guarded a (p x)) (hg : ∀ x, a < L x)
    (hs : ∀ x, Fintype.card (Block s (Fin (n x))) * a < L x)
    (hw : ∀ x i, ∃ v, p x i v) :
    ∃ v : (x : X) → Fin (m x) → Ω.k (χ x), RCost.Center E v ∧ ∀ x i, p x i (v x) := by
  let r x := partialState (Ω.H (χ x)) (p x) (L x) a
  have h0 : HasRun E (fun x => r x 0) := by
    have hz : RCost.Center E (fun x => (0 : Fin (m x) → Ω.k (χ x))) := fun _ _ _ => F.zero
    refine ⟨_,RCost.Center.pack (θ := fun x => (0 : Fin (m x) → Ω.k (χ x))) hz hm,
      fun x => ⟨0,?_,?_,rfl⟩⟩
    · rw [done_zero]
      exact feasible_start (hp x) (by rw [size]; exact hg x) (hw x) 0
    · exact fun _ => (hgt_zero (Ω.H (χ x)) (Ω.k (χ x))).trans (Nat.le_add_left _ _)
  have hb : Loop.Fits E m r := by
    refine ⟨_,hm.small.nb.bits.max (hL.small.bits.add (.const 2)),?_⟩
    rintro x t _ _ ⟨v,_,hh,rfl⟩
    exact Sparse.height_vec (f := fun i => enc (Ω.H (χ x)) (v i))
      (fun i => (height_enc (Ω.H (χ x)) _).trans (hh i))
  have hr : HasRun E (fun x => r x (m x)) := by
    apply P.iterate hm r h0 hb
    intro Y φ D g t ht hlt u hu hs'
    unfold r partialState at hs'
    choose v hf hh he using hs'
    have hv : RCost.Center D v := unpackRead (v := v) (hL.comp g) (hu.congr he) hh
    let j (y : Y) : Fin (m (φ y)) := ⟨t y,hlt y⟩
    obtain ⟨z,hz,hg',ht'⟩ := (h.comp g).next (hn.comp g) (hm.comp g) (hL.comp g)
      (v := v) hv j ht (fun y => hp (φ y)) (fun y => hg (φ y)) (fun y => hs (φ y)) hf
    let w (y : Y) := replace (v y) (j y) (z y)
    have hw : RCost.Center D w := replaceCost (v := v) (j := j) ht hv hz
    refine ⟨_,RCost.Center.pack (θ := w) hw (hm.comp g),fun y => ⟨w y,ht' y,?_,rfl⟩⟩
    intro i
    unfold w replace
    split
    · obtain ⟨q,hq⟩ := indexed (hg' y)
      rw [← hq]
      exact (hgt_grid (Ω.H (χ (φ y))) (Ω.k (χ (φ y))) q.val).trans (Nat.add_le_add_right q.isLt.le _)
    · exact hh y i
  obtain ⟨u,hu,hs'⟩ := hr
  unfold r partialState at hs'
  choose v hf hh he using hs'
  refine ⟨v,unpackRead (v := v) hL (hu.congr he) hh,?_⟩
  intro x
  exact feasible_end (show feasible _ _ (p x) Finset.univ (v x) from
    (done_all _) ▸ hf x)

end UCost.Initial

end

/-!
Use a single interpolation line from the identity to impose
invertibility after all compact conditions have been met.
-/
noncomputable section
namespace UCost.Initial
open WSlope.Global WSlope.Param.Init UCost.Local

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n m L : X → ℕ} {s a : ℕ}
    {p : (x : X) → Block s (Fin (n x)) → Frame (m x) (Ω.k (χ x)) → Prop}

theorem Conditions.choose (h : Conditions E p)
    (hn : N E n) (hm : N E m) (hL : N E L)
    (hp : ∀ x, guarded a (p x)) (hg : ∀ x, a < L x)
    (hs : ∀ x, m x + Fintype.card (Block s (Fin (n x))) * a < L x)
    (hw : ∀ x i, ∃ v, p x i v) :
    ∃ v : (x : X) → Frame (m x) (Ω.k (χ x)), RCost.Center E v ∧
      ∀ x, (U (v x)).det ≠ 0 ∧ ∀ i, p x i (v x) := by
  obtain ⟨b,hb,hp'⟩ := h.greedy hn (hm.mul hm) hL hp hg
    (fun x => (Nat.le_add_left _ _).trans_lt (hs x)) hw
  let v (x : X) (t : Ω.k (χ x)) := segment (origin (m x) (Ω.k (χ x))) (b x) t
  let q (x : X) (t : Ω.k (χ x)) := (U (v x t)).det ≠ 0 ∧ ∀ i, p x i (v x t)
  have hit (x : X) : ∃ t ∈ points (Ω.H (χ x)) (Ω.k (χ x)) (L x), q x t := by
    obtain ⟨t,ht,hd,he⟩ := segment_hit (G := points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (det_origin (m x) (Ω.k (χ x)))
      (hp x) (hp' x) (by rw [size]; exact
        (Nat.add_le_add_right (det_bound (m x) (Ω.k (χ x))) _).trans_lt (hs x))
    rw [det_at] at hd
    exact ⟨t,ht,hd,he⟩
  have test : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → Ω.k (χ (φ y)), F D t → B D (fun y => q (φ y) (t y)) := by
    intro Y φ D g t ht
    let w (y : Y) := v (φ y) (t y)
    have hw : RCost.Center D w :=
      segmentCost (x := fun y => origin (m (φ y)) (Ω.k (χ (φ y)))) (y := fun y => b (φ y))
        (originRead (hm.comp g)) (hb.comp g) ht
    exact ((Mat.det (A := fun y => U (w y)) (frameRead (w := w) (hm.comp g) hw)
      (hm.comp g)).ne F.zero).and ((h.comp g).allCost (v := w) (hn.comp g) hw)
  obtain ⟨t,ht,_,hq⟩ := pickGrid hL (p := q) test hit
  exact ⟨fun x => v x (t x),segmentCost (x := fun x => origin (m x) (Ω.k (χ x))) (y := b)
    (originRead hm) hb ht,hq⟩

end UCost.Initial

end

/-!
A deterministic initialization theorem. A reference witness is used
only to justify the numerical acceptance tests, never supplied as data.
-/
noncomputable section
namespace UCost.Initial
open WSlope WSlope.Global WSlope.Param WSlope.Param.Init UCost.Local
open WScaling.Polynomial

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
    {E : Env Ω χ} {n m : X → ℕ} {s d : ℕ}
    {M : (x : X) → Square (m x) (Ω.k (χ x))}
    {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))} {sys : (v : Ω.I) → System s d ι (Ω.k v)}
    [Fintype ι] [DecidableEq ι]

theorem Trial.initialize (h : Trial E (fun x => augment (A x)) sys)
    (hn : N E n) (hM : Mat E M)
    (ht : ∀ v i, ∃ q, Equivariant ((sys v).tests i) q)
    (hc : ∀ x, ∃ c, (WScaling.Polynomial.affine (M x) (augment (A x)) c).det ≠ 0 ∧
      Certified (sys (χ x)) (startTable 1 d (M x) (augment (A x)) c)) :
    ∃ y : (x : X) → Fin (n x + m x * m x) → Ω.k (χ x), RCost.Center E y ∧
      ∀ x, Success (M x) (A x) (sys (χ x)) 1 (y x) := by
  obtain ⟨a,ha⟩ := h.limit
  let L x := m x + ((n x + m x*m x)^s * a + a) + 1
  have hL : N E L := (h.order.add (((h.labels.pow s).mul (.const (a))).add
    (.const (a)))).add (.const 1)
  have hg (x : X) : m x + a < L x :=
    Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  have hs (x : X) : m x + Fintype.card (Labels s (n x) (m x)) * a < L x := by
    apply Nat.lt_succ_of_le
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_right
    simpa using (card_blocks (μ := Fin (n x + m x * m x)) (s := s))
  choose c hu hh using hc
  let T := fun x => Classical.choice (blocks_of_rank _ (h.rank x) s)
  let v x := Init.read (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) (T x) 1 (sys (χ x))
  have hv (x : X) (e) : CertifiedAt (sys (χ x))
      (startTable 1 d (M x) (augment (A x)) (c x)) e (v x e) := by
    obtain ⟨o,ho⟩ := (hh x).2 e
    have he : v x e = o := read_eq (T x) (h.rank x) (ht (χ x)) (hu x) ho (hh x).1
      (by rw [size,ha]; exact hg x)
    exact he.symm ▸ ho
  let p x e u := Regular (sys (χ x)) (v x e) (frameSlice (T x) 1 e u)
  have tp : Conditions E p := Trial.conditions (A := A) h hL T
  obtain ⟨u,hu',hok⟩ := tp.choose h.labels h.order hL (a := a)
    (fun x e => by rw [← ha (χ x)]; exact frame_guard (T x) 1 e)
    (fun x => (Nat.le_add_left _ _).trans_lt (hg x)) hs
    (fun x e => frame_regular (T x) (ht (χ x)) (hu x) (hv x e))
  refine ⟨fun x => Init.center (n x) (M x) (u x),centerRead (w := u) hn h.order hM hu',?_⟩
  intro x
  obtain ⟨hdet,hreg⟩ := hok x
  exact ⟨center_zero _ _ _,center_det _ _ hdet,(hh x).1,
    fun e => ⟨v x e,frame_certified (L := T x) (h.rank x) (ht (χ x)) (hv x e) hdet (hreg e)⟩⟩

end UCost.Initial

end
