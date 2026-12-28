import WeightedEdmonds.Model.PolynomialRing
import WeightedEdmonds.Tables.Nodes
import WeightedEdmonds.Tables.Storage

/-!
Reconstruct a new sparse snapshot in one coordinate. Every requested row
chooses one covering block. When there are too few labels for a block,
each needed row is already in the snapshot.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
  {E : Env Ω χ} {n p b : X → ℕ} {s d : ℕ}
  [Fintype ι] [DecidableEq ι] {sys : (x : X) → System s d ι (Ω.k (χ x))}
  {A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}
  {v : (x : X) → Fin (n x) → Ω.k (χ x)} {z : (x : X) → Ω.k (χ x)} {j : (x : X) → Fin (n x)}

theorem Device.cell (h : Device E sys A)
    (hv : Sparse.Data E (fun x => observe s (moved (A x) (v x))))
    (hg : ∀ x, Works (sys x) (A x) (v x))
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (moved (A x) (v x) i a) ≤ b x)
    (hj : N E (fun x => (j x).val))
    (i : (x : X) → Fin (p x)) (hi : N E (fun x => (i x).val))
    (a : (x : X) → Sparse.Row s d (n x)) (ha : Sparse.RowAt E a)
    (t : Fin (d+1)) :
    F E (fun x => moved (A x) (v x) (i x) (Function.update (a x).val (j x) t)) := by
  apply F.split ((N.const s).lt h.labels)
  · intro Y φ D g hs
    let i' := fun y => i (φ y)
    let j' := fun y => j (φ y)
    let a' := fun y => a (φ y)
    let M := fun y => moved (A (φ y)) (v (φ y))
    have ht : Sparse.Data D (fun y => observe s (M y)) :=
      fun e => hv (g.trans e)
    obtain ⟨e,he,hc⟩ := Sparse.cover (a := a') (j := j') (h.labels.comp g)
      (Sparse.RowAt.comp (a := a) ha g) (hj.comp g) hs
    have hline := (h.comp g).recover (v := fun y => v (φ y)) ht hs (fun y => hg (φ y))
      (hb.comp g) (fun y => hh (φ y)) he j' (hj.comp g) (fun y => (hc y).1)
    exact coveredCost (M := M) (j := j') (i := i') (a := a') he
      (Sparse.RowAt.comp (a := a) ha g) (hi.comp g) hc ht hline t
  · intro Y φ D g hs
    exact smallCost (M := fun y => moved (A (φ y)) (v (φ y)))
      (j := fun y => j (φ y)) (i := fun y => i (φ y)) (a := fun y => a (φ y))
      (Sparse.RowAt.comp (a := a) ha g) (hi.comp g) (hj.comp g)
      (fun y => Nat.le_of_not_lt (hs y)) (fun e => hv (g.trans e)) t

theorem Device.advance (h : Device E sys A)
    (hv : Sparse.Data E (fun x => observe s (moved (A x) (v x))))
    (hg : ∀ x, Works (sys x) (A x) (v x))
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (moved (A x) (v x) i a) ≤ b x)
    (hj : N E (fun x => (j x).val)) (hz : F E z) :
    Sparse.Data E (fun x => observe s (moved (moved (A x) (v x)) (oneCoord (j x) (z x)))) := by
  intro Y φ D g i hi a ha
  apply rowCost (M := fun y => moved (A (φ y)) (v (φ y)))
    (a := a) (i := i) (j := fun y => j (φ y)) ha (hj.comp g) (hz.comp g)
  exact (h.comp g).cell (v := fun y => v (φ y)) (j := fun y => j (φ y))
    (fun e => hv (g.trans e)) (fun y => hg (φ y))
      (hb.comp g) (fun y => hh (φ y)) (hj.comp g) i hi a ha

end UCost.Local

end

/-!
The only state maintained while trying a scalar ray is its live flag
and, on success, the sparse table at the current cut of the displacement.
A failed point has no pending table or arithmetic work.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

export Cost.Local (book book_live book_dead book_height)
variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
    {s d : ℕ} {E : Env Ω χ} {n p b r : X → ℕ} {sys : (x : X) → System s d ι (Ω.k (χ x))}
  {A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))} {v : (x : X) → Fin (n x) → Ω.k (χ x)}

def Book (E : Env Ω χ) (sys : (x : X) → System s d ι (Ω.k (χ x)))
    (A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x)))
    (v : (x : X) → Fin (n x) → Ω.k (χ x)) (r : X → ℕ) :=
  P E (fun x => book (Ω.H (χ x)) (sys x) (A x) (v x) (r x))

theorem Book.comp (h : Book E sys A v r) {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}
    (g : From E φ D) : Book D (fun y => sys (φ y)) (fun y => A (φ y))
      (fun y => v (φ y)) (fun y => r (φ y)) :=
  P.comp h g

theorem Book.test (h : Book E sys A v r) :
    B E (fun x => Live (sys x) (A x) (v x) (r x)) := P.fst h

theorem Book.read (h : Book E sys A v r)
    (hl : ∀ x, Live (sys x) (A x) (v x) (r x)) (hn : N E n)
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (stage (A x) (v x) (r x) i a) ≤ b x) :
    Sparse.Data E (fun x => observe s (stage (A x) (v x) (r x))) := by
  refine Sparse.data_of_pack (V := fun x => observe s (stage (A x) (v x) (r x)))
    hn ?_ hb (fun x i a => hh x i a.val)
  exact (P.snd h).congr fun x => by rw [book_live _ _ _ _ (hl x)]; rfl

theorem deadBook (h : ∀ x, ¬Live (sys x) (A x) (v x) (r x)) :
    Book E sys A v r :=
  ((P.lit 0).pair (P.lit 0)).congr fun x => (book_dead _ _ _ _ (h x)).symm

theorem fullBook (h : ∀ x, Live (sys x) (A x) (v x) (r x))
    (hp : P E (fun x => Sparse.pack (enc (Ω.H (χ x))) (observe s (stage (A x) (v x) (r x))))) :
    Book E sys A v r :=
  ((P.lit 1).pair hp).congr fun x => (book_live _ _ _ _ (h x)).symm

end UCost.Local

end

/-! A scalar ray, charged end to end. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
  {E : Env Ω χ} {n p b : X → ℕ} {s d : ℕ}
  [Fintype ι] [DecidableEq ι] {sys : (x : X) → System s d ι (Ω.k (χ x))}
  {A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}
  {v : (x : X) → Fin (n x) → Ω.k (χ x)}

omit [DecidableEq ι] in
theorem Device.start (h : Device E sys A) : Book E sys A v (fun _ => 0) := by
  apply fullBook (fun _ => live_zero _ _ _)
  simp only [stage_zero]
  exact Sparse.Data.pack (V := fun x => observe s (A x)) h.saved h.labels h.precision

theorem Device.pass (h : Device E sys A)
    (hv : RCost.Center E v) (hb : Bits E b)
    (j : (x : X) → Fin (n x)) (hj : N E (fun x => (j x).val))
    (hh : ∀ x i a, hgt (Ω.H (χ x)) (stage (A x) (v x) (j x).val i a) ≤ b x)
    (hr : Book E sys A v (fun x => (j x).val))
    (hl : ∀ x, Live (sys x) (A x) (v x) (j x).val)
    (hg : ∀ x, Works (sys x) (A x) (cut (v x) (j x).val)) :
    Book E sys A v (fun x => (j x).val + 1) := by
  apply fullBook (fun x => (live_succ _ _ _ (j x)).mpr ⟨hl x,hg x⟩)
  simp only [stage_step]
  have ht : Sparse.Data E (fun x => observe s
      (moved (stage (A x) (v x) (j x).val) (oneCoord (j x) (v x (j x))))) :=
    h.advance (v := fun x => cut (v x) (j x).val) (j := j)
    (hr.read hl h.labels hb hh) hg hb hh hj (hv (From.refl E) j hj)
  exact Sparse.Data.pack (V := fun x => observe s
    (moved (stage (A x) (v x) (j x).val) (oneCoord (j x) (v x (j x)))))
    ht h.labels h.precision

theorem Device.tick (h : Device E sys A)
    (hv : RCost.Center E v) (hb : Bits E b)
    (j : (x : X) → Fin (n x)) (hj : N E (fun x => (j x).val))
    (hh : ∀ x i a, hgt (Ω.H (χ x)) (stage (A x) (v x) (j x).val i a) ≤ b x)
    (hr : Book E sys A v (fun x => (j x).val)) :
    Book E sys A v (fun x => (j x).val + 1) := by
  unfold Book
  apply P.split hr.test
  · intro Y φ D g hl
    have ht := (h.comp g).test (v := fun y => cut (v (φ y)) (j (φ y)).val)
      ((hr.comp g).read hl (h.labels.comp g) (hb.comp g) (fun y => hh (φ y)))
    apply P.split ht
    · intro Z τ U e hg
      exact (h.comp (g.trans e)).pass (v := fun z => v (φ (τ z)))
        (fun a => hv ((g.trans e).trans a)) (hb.comp (g.trans e)) (fun z => j (φ (τ z)))
        (hj.comp (g.trans e)) (fun z => hh (φ (τ z))) (hr.comp (g.trans e))
        (fun z => hl (τ z)) hg
    · intro Z τ U e hn
      exact deadBook (sys := fun z => sys (φ (τ z))) (A := fun z => A (φ (τ z)))
        (v := fun z => v (φ (τ z))) (r := fun z => (j (φ (τ z))).val + 1)
        (fun z hh => hn z ((live_succ _ _ _ (j (φ (τ z)))).mp hh).2)
  · intro Y φ D g hn
    exact deadBook (sys := fun y => sys (φ y)) (A := fun y => A (φ y))
      (v := fun y => v (φ y)) (r := fun y => (j (φ y)).val + 1)
      (fun y hh => hn y ((live_succ _ _ _ (j (φ y))).mp hh).1)

theorem Device.sweep (h : Device E sys A)
    (hv : RCost.Center E v) (hb : Bits E b)
    (hh : ∀ x r, r ≤ n x → ∀ i a, hgt (Ω.H (χ x)) (stage (A x) (v x) r i a) ≤ b x) :
    Book E sys A v n := by
  apply P.loop h.labels (a := fun x r => book (Ω.H (χ x)) (sys x) (A x) (v x) r)
    (h.start (v := v))
  · intro Y φ D g r hr hlt hw
    exact (h.comp g).tick (v := fun y => v (φ y)) (fun a => hv (g.trans a))
      (hb.comp g) (fun y => ⟨r y,hlt y⟩) hr
      (fun y => hh (φ y) (r y) (hlt y).le) hw
  · exact ⟨_,(Bits.const 2).max (Sparse.bound_bits (d := d)
      h.labels.small h.precision.small hb),
      fun x r hr => book_height _ _ _ _ _ (hh x r hr)⟩

end UCost.Local

end

/-! Charged interpolation on an input-dependent subset of successful probes. -/

noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
  {E : Env Ω χ} {L : X → ℕ}

export Cost.Local (probe probe_inj)

theorem blendCost (hL : N E L)
    (ok : (x : X) → Fin (L x) → Prop) [∀ x, DecidablePred (ok x)]
    (h : (x : X) → Fin (L x) → Ω.k (χ x))
    (hok : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ i : (y : Y) → Fin (L (φ y)), N D (fun y => (i y).val) →
      B D (fun y => ok (φ y) (i y)))
    (hh : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ i : (y : Y) → Fin (L (φ y)), N D (fun y => (i y).val) →
      (∀ y, ok (φ y) (i y)) → F D (fun y => h (φ y) (i y))) :
    F E (fun x => blend (ok x) (probe (Ω.H (χ x)) (L x)) (h x)) := by
  unfold blend
  apply F.sum hL
  intro Y φ D g i hi
  apply F.ite (hok g i hi)
  · intro Z θ U e hl
    apply (hh (g.trans e) (fun z => i (θ z)) (hi.comp e) hl).mul
    apply F.prod (hL.comp (g.trans e))
    intro W τ V r j hj
    have hn : B V (fun w => j w ≠ i (θ (τ w))) :=
      (hj.eq (hi.comp (e.trans r))).not.congr fun _ => not_congr Fin.ext_iff.symm
    apply F.branch ((hok (g.trans (e.trans r)) j hj).and hn)
    · exact (F.one.sub (F.grid hj)).mul
        ((F.grid (hi.comp (e.trans r))).sub (F.grid hj)).inv
    · exact F.one
  · exact fun _ _ => F.zero

end UCost.Local

end

/-!
A charged sparse-to-sparse displacement. Only words on the original
support cutoff are read. No symbolic line coefficient is stored.
-/

noncomputable section
set_option maxHeartbeats 800000
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
  {E : Env Ω χ} {n p b : X → ℕ} {s d : ℕ}
  [Fintype ι] [DecidableEq ι] {sys : (x : X) → System s d ι (Ω.k (χ x))}
  {A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}
  {v : (x : X) → Fin (n x) → Ω.k (χ x)}

def SafeHeight (Ω : Spec) [Work Ω] {χ : X → Ω.I}
    (sys : (x : X) → System s d ι (Ω.k (χ x))) (A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x)))
    (v : (x : X) → Fin (n x) → Ω.k (χ x)) (b : X → ℕ) : Prop :=
  ∀ x (l : Fin (samples (n x) (sys x))) r, r ≤ n x → ∀ i a,
    hgt (Ω.H (χ x)) (stage (A x) (ray (v x) (grid (Ω.H (χ x)) l.val)) r i a) ≤ b x

theorem Device.rayBook (h : Device E sys A)
    (hv : RCost.Center E v) (hb : Bits E b) (hh : SafeHeight Ω (χ := χ) sys A v b)
    {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)} (g : From E φ D)
    (l : (y : Y) → Fin (samples (n (φ y)) (sys (φ y)))) (hl : N D (fun y => (l y).val)) :
    Book D (fun y => sys (φ y)) (fun y => A (φ y))
      (fun y => ray (v (φ y)) (grid (Ω.H ((χ ∘ φ) y)) (l y).val)) (fun y => n (φ y)) :=
  (h.comp g).sweep (fun e j hj => (F.grid (hl.comp e)).mul (hv (g.trans e) j hj))
    (hb.comp g) (fun y => hh _ (l y))

theorem Device.output (h : Device E sys A)
    (hv : RCost.Center E v) (hb : Bits E b) (hh : SafeHeight Ω (χ := χ) sys A v b) :
    Sparse.Data E (fun x => observe s (moved (A x) (v x))) := by
  classical
  intro Y φ D g i hi a ha
  let ok := fun y => survivors (sys (φ y)) (A (φ y)) (v (φ y))
    (probe (Ω.H (χ (φ y))) (samples (n (φ y)) (sys (φ y))))
  let out := fun y (l : Fin (samples (n (φ y)) (sys (φ y)))) =>
    stage (A (φ y)) (ray (v (φ y)) (grid (Ω.H (χ (φ y))) l.val)) (n (φ y)) (i y) (a y).val
  refine F.congr (blendCost (h.sampleCount.comp g) ok out ?_ ?_) ?_
  · intro Z τ U e l hl
    exact (h.rayBook hv hb hh (g.trans e) l hl).test
  · intro Z τ U e l hl ht
    exact (h.rayBook hv hb hh (g.trans e) l hl).read ht (h.labels.comp (g.trans e))
      (hb.comp (g.trans e)) (fun z => hh _ (l z) _ le_rfl)
      (From.refl U) (fun z => i (τ z)) (hi.comp e) (fun z => a (τ z)) (ha.comp e)
  · intro y
    exact interpolate (h.cert (φ y)) _ _ (probe_inj (Ω.k (χ (φ y))) _) (i y) (a y).val (out y)
      (fun _ _ => rfl)

end UCost.Local

end

/-! Height budgets for the exact values behind a sequence of probes. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval
open WScaling.Polynomial

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n m : X → ℕ}
    {c : (x : X) → Fin (n x) → Ω.k (χ x)}
    {M : (x : X) → Square (m x) (Ω.k (χ x))} {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))}

omit [Work Ω] in
theorem sup_bound (hn : Small E n) {a : (x : X) → Fin (n x) → ℕ}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      Bits D (fun y => a (σ y) (i y))) :
    Bits E (fun x => Finset.univ.sup (a x)) := by
  obtain ⟨b,hb,h⟩ := Bits.uniform hn (a := a) ha
  exact hb.mono (fun x => Finset.sup_le fun i _ => h x i)

theorem center_bound (hn : Small E n) (hc : RCost.Center E c) :
    ∃ b, Bits E b ∧ ∀ x i, hgt (Ω.H (χ x)) (c x i) ≤ b x :=
  Bits.uniform hn (a := fun x i => hgt (Ω.H (χ x)) (c x i))
    (fun g i hi => (hc g i hi).bits)

export Cost.Local (matBound matBound_le)

theorem mat_bound (hm : Small E m) (hM : Mat E M) :
    Bits E (fun x => matBound (Ω.H (χ x)) (M x)) := by
  apply sup_bound hm
  intro Y φ D e i hi
  apply sup_bound (hm.comp e)
  intro Z σ U g j hj
  exact (hM (e.trans g) _ j (hi.comp g) hj).bits

/-- Uniform scalar access also for the variable list of coefficient matrices. -/
def Coefficients (E : Env Ω χ) (A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))) : Prop :=
  ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ i : (y : Y) → Fin (n (φ y)), N D (fun y => (i y).val) →
      Mat D (fun y => A (φ y) (i y))

theorem Coefficients.comp (ha : Coefficients E A) (g : From E φ D) :
    Coefficients D (fun y => A (φ y)) := fun e => ha (g.trans e)

theorem matrix_bounds (hn : Small E n) (hm : Small E m)
    (hM : Mat E M) (hA : Coefficients E A) :
    ∃ b, Bits E b ∧ (∀ x i j, hgt (Ω.H (χ x)) (M x i j) ≤ b x) ∧
      ∀ x l i j, hgt (Ω.H (χ x)) (A x l i j) ≤ b x := by
  obtain ⟨b,hb,h⟩ := Bits.uniform hn (a := fun x i => matBound (Ω.H (χ x)) (A x i))
    (fun g i hi => mat_bound (hm.comp g) (hA g i hi))
  refine ⟨_,(mat_bound hm hM).max hb,?_,?_⟩
  · exact fun x i j => (matBound_le _ i j).trans (le_max_left _ _)
  · exact fun x l i j => (matBound_le _ i j).trans ((h x l).trans (le_max_right _ _))

end UCost.Local

end

/-!
The evaluation procedure for the actual weighted pencil, including
all intermediate height bounds. The exponents and normalization need
no direct arithmetic once the sparse chart is available.
-/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval
open WScaling WScaling.Polynomial WScaling.Interface
open _root_.RCost (heightBound clearBound lane_bound)

variable {Ω : Spec} {X ι : Type} {χ : X → Ω.I} [Work Ω] [∀ v, DecidableEq (Ω.k v)]
    {E : Env Ω χ} {n m p B : X → ℕ} {s d : ℕ}
    {c y : (x : X) → Fin (n x) → Ω.k (χ x)}
    {M : (x : X) → Square (m x) (Ω.k (χ x))} {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))}
    {w : (x : X) → Weight (n x)} {μ : X → ℤ}
    [Fintype ι] [DecidableEq ι] {sys : (x : X) → System s d ι (Ω.k (χ x))}

omit [Work Ω] [∀ v, DecidableEq (Ω.k v)] in
private theorem height_bits (hn : Bits E n) (hm : Bits E m) (hb : Bits E B) :
    Bits E (fun x => heightBound (n x) (m x) (B x)) := by
  have hc : Bits E (fun x => clearBound (n x) (m x) (B x)) :=
    (Bits.const 2).add ((((hn.add (.const 1)).mul (hm.mul hm)).add hn).mul hb)
  have hv := (Bits.const 2).add (hm.mul hc)
  exact (((((hv.add ((hv.add (.const 2)).add hm)).add (.const 2)).add
    ((hn.add (.const 1)).mul hm)).add (.const 2)).add (hm.mul hm)).add (hv.add hv)

omit [∀ v, DecidableEq (Ω.k v)] [DecidableEq ι] in
theorem Device.uniformHeight
    (h : Device E sys (fun x => coefficients d (c x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (pencil (M x) (A x)).det ≤ d)
    (hm : N E m) (hM : Mat E M) (hA : Coefficients E A)
    (hc : RCost.Center E c) (hy : RCost.Center E y) :
    ∃ b, Bits E b ∧ SafeHeight Ω (χ := χ) sys (fun x => coefficients d (c x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x))) (fun x => y x - c x) b := by
  obtain ⟨B,hB,hD,hU⟩ := matrix_bounds h.labels.small hm.small hM hA
  obtain ⟨C,hC,hc'⟩ := center_bound h.labels.small hc
  obtain ⟨Y,hY,hy'⟩ := center_bound h.labels.small hy
  let hg := h.sampleCount.small.bits.add (.const 2)
  let hv := (hg.add ((hY.add hC).add (.const 1))).max (.const 2)
  let hz := (hv.add hC).add (.const 1)
  refine ⟨_,height_bits h.labels.small.bits hm.small.bits (hB.max hz),?_⟩
  intro x l r _ i a
  rw [stage,moved_coefficients _ _ _ (current_degree (hd x) _ _ _)]
  refine lane_bound (fun i j => (hD x i j).trans (le_max_left _ _))
    (fun l i j => (hU x l i j).trans (le_max_left _ _)) ?_ _ _ i.val (box (Fin (n x)) d a)
  intro j
  refine le_max_of_le_right ((hgt_add (Ω.H (χ x)) _ _).trans (Nat.add_le_add_right ?_ 1))
  refine Nat.add_le_add ?_ (hc' x j)
  unfold cut
  split
  · apply le_max_of_le_left
    exact (hgt_mul (Ω.H (χ x)) _ _).trans (Nat.add_le_add
      ((hgt_grid (Ω.H (χ x)) (Ω.k (χ x)) l.val).trans (Nat.add_le_add_right l.isLt.le 2))
      ((hgt_sub (Ω.H (χ x)) _ _).trans (Nat.add_le_add_right (Nat.add_le_add (hy' x j) (hc' x j)) 1)))
  · exact le_max_of_le_right (hgt_zero (Ω.H (χ x)) (Ω.k (χ x)))

theorem Device.current_table
    (h : Device E sys (fun x => coefficients d (c x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (pencil (M x) (A x)).det ≤ d)
    (hm : N E m) (hM : Mat E M) (hA : Coefficients E A)
    (hc : RCost.Center E c) (hy : RCost.Center E y) :
    Sparse.Data E (fun x => snapshot s d (y x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x))) := by
  obtain ⟨b,hb,hh⟩ := h.uniformHeight hd hm hM hA hc hy
  have hv : RCost.Center E (fun x => y x - c x) :=
    fun g j hj => (hy g j hj).sub (hc g j hj)
  intro Y φ D g i hi a ha
  apply (h.output hv hb hh g i hi a ha).congr
  intro u
  dsimp only
  rw [moved_coefficients _ _ _ (current_degree (hd _) _ _ _),sub_add_cancel]
  rfl

theorem Device.current_value
    (h : Device E sys (fun x => coefficients d (c x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (pencil (M x) (A x)).det ≤ d)
    (hm : N E m) (hM : Mat E M) (hA : Coefficients E A)
    (hc : RCost.Center E c) (hy : RCost.Center E y)
    {i : (x : X) → Fin (p x)} (hi : N E (fun x => (i x).val)) :
    F E (fun x => MvPolynomial.eval (y x)
      (current (pencil (M x) (A x)).det (w x) (μ x) (p x) (i x))) := by
  exact (h.current_table hd hm hM hA hc hy (From.refl E) i hi
    (fun x => zeroIndex s d (Fin (n x))) (fun _ _ _ => N.const 0)).congr
    fun x => snapshot_zero s d _ _ _

end UCost.Local

end

/-!
Coefficient extraction by at most `s` masks. The mask recipes use
the working-field grid, hence do not require hidden field constants.
-/

noncomputable section
set_option maxHeartbeats 650000
namespace UCost.Local
open WSlope WSlope.Global WScaling.Polynomial WScaling.Interface
open MvPolynomial

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n p : X → ℕ} {d s : ℕ}
    {c v : (x : X) → Fin (n x) → Ω.k (χ x)}
    {Q : (x : X) → Poly (n x) (Ω.k (χ x))}

structure Reads (E : Env Ω χ) (Q : (x : X) → Poly (n x) (Ω.k (χ x))) : Prop where
  read : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ v : (y : Y) → Fin (n (φ y)) → Ω.k (χ (φ y)), RCost.Center D v →
      F D (fun y => eval (v y) (Q (φ y)))

theorem Reads.comp (h : Reads E Q) (g : From E φ D) :
    Reads D (fun y => Q (φ y)) := ⟨fun e => h.read (g.trans e)⟩

theorem Reads.shifted (h : Reads E Q) (hc : RCost.Center E c) :
    Reads E (fun x => WeightedCube.shift (c x) (Q x)) := by
  constructor
  intro Y φ D g y hy
  exact (h.read g (fun z => y z + c (φ z))
    (fun e i hi => (hy e i hi).add (hc (g.trans e) i hi))).congr
    (fun _ => (shift_eval ..).symm)

export Cost.Local (nodes)

theorem nodeFactor {u : X → Fin (d+1)} (hu : N E (fun x => (u x).val))
    (j : Fin (d+1)) :
    F E (fun x => (powers (nodes (Ω.H (χ x)) d : Nodes d (Ω.k (χ x))))⁻¹ (u x) j) := by
  apply F.congr (f := fun x => ∑ r : Fin (d+1),
    if u x = r then (powers (nodes (Ω.H (χ x)) d : Nodes d (Ω.k (χ x))))⁻¹ r j else 0)
  · apply F.sum_const
    intro r
    apply F.branch ((hu.eq (.const r.val)).congr fun _ => Fin.ext_iff.symm) _ F.zero
    apply inverseFixed
    intro i j
    exact (F.grid (.const i.val)).pow_const j.val
  · intro x
    simp

theorem cost_scale (hv : RCost.Center E v) {j : (x : X) → Fin (n x)}
    (hj : N E (fun x => (j x).val)) {z : (x : X) → Ω.k (χ x)} (hz : F E z) :
    RCost.Center E (fun x => scaleAt (v x) (j x) (z x)) := by
  intro Y φ D e i hi
  simp only [scaleAt,Fin.ext_iff]
  exact (F.branch ((hj.comp e).eq hi) (hz.comp e) F.one).mul (hv e i hi)

theorem selectCost (hq : Reads E Q) {a : (x : X) → Sparse.Row s d (n x)}
    (ha : Sparse.RowAt E a) {r : ℕ} {f : (x : X) → Fin r → Fin (n x)}
    (hf : Sparse.Tuple E f) (L : List (Fin r)) (hv : RCost.Center E v) :
    F E (fun x => sampleSelect (nodes (Ω.H (χ x)) d) (a x).val (fun y => eval y (Q x))
      (L.map (f x)) (v x)) := by
  induction L generalizing v with
  | nil => exact hq.read (From.refl E) _ hv
  | cons i L ih =>
    simp only [List.map_cons,sampleSelect,sampleMask]
    apply F.sum_const
    intro j
    exact (nodeFactor (u := fun x => (a x).val (f x i))
      (ha.apply (i := fun x => f x i) (hf i)) j).mul
      (ih (cost_scale hv (j := fun x => f x i) (hf i) (F.grid (.const j.val))))

end UCost.Local

end

/-! Entire sparse snapshots from a uniform scalar evaluator. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WScaling.Polynomial WScaling.Interface
open MvPolynomial

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n p : X → ℕ} {d s : ℕ}
    {c : (x : X) → Fin (n x) → Ω.k (χ x)}
    {Q : (x : X) → Poly (n x) (Ω.k (χ x))}

theorem onSetCost {r : ℕ} {f : (x : X) → Fin r → Fin (n x)}
    (hf : Sparse.Tuple E f) :
    RCost.Center E (fun x => (onSet ((List.finRange r).map (f x)) : Fin (n x) → Ω.k (χ x))) := by
  intro Y φ D g i hi
  simp only [onSet,List.mem_map,List.mem_finRange,true_and]
  apply F.branch _ F.one F.zero
  exact B.ex_const fun j => (((hf j).comp g).eq hi).congr fun _ => Fin.ext_iff.symm

theorem Reads.extractList (h : Reads E Q)
    (hd : ∀ x i, degreeOf i (Q x) ≤ d) {a : (x : X) → Sparse.Row s d (n x)}
    (ha : Sparse.RowAt E a) {r : ℕ} {f : (x : X) → Fin r → Fin (n x)}
    (hf : Sparse.Tuple E f)
    (hc : ∀ x j, (a x).val j ≠ 0 → ∃ i, f x i = j) :
    F E (fun x => coeff (box (Fin (n x)) d (a x).val) (Q x)) := by
  apply (selectCost (v := fun x => onSet ((List.finRange r).map (f x))) h ha hf (List.finRange r) (onSetCost hf)).congr
  intro x
  apply readCoefficient_eq _ _ _ _ _ (hd x)
  · intro j hj
    rw [box_apply]
    by_contra hz
    obtain ⟨i,hi⟩ := hc x j (fun he => hz (by rw [he]; rfl))
    exact hj (List.mem_map.mpr ⟨i,by simp,hi⟩)
  · intro j
    exact (box_apply _ j).symm

theorem Reads.extract (h : Reads E Q) (hn : N E n)
    (hd : ∀ x i, degreeOf i (Q x) ≤ d) {a : (x : X) → Sparse.Row s d (n x)}
    (ha : Sparse.RowAt E a) :
    F E (fun x => coeff (box (Fin (n x)) d (a x).val) (Q x)) := by
  apply F.split ((N.const 0).lt hn)
  · intro Y φ D g hp
    let f (y : Y) (i : Fin s) : Fin (n (φ y)) :=
      ⟨(Sparse.labels (a (φ y)) i).val - 1,by
        have := (Sparse.labels (a (φ y)) i).isLt
        have := hp y
        omega⟩
    apply (h.comp g).extractList (fun y => hd (φ y)) (a := fun y => a (φ y)) (ha.comp g) (f := f)
    · exact fun i => (((ha.labelsCost hn) i).comp g).sub (.const 1)
    · intro y j hj
      let r : Fin s := ⟨Sparse.index (a (φ y)) j,Sparse.index_lt _ _ hj⟩
      have he : Sparse.labels (a (φ y)) r = j.succ := (Cost.Sparse.labels_eq _ _ _).mpr ⟨hj,rfl⟩
      exact ⟨r,Fin.ext (by simp [f,he])⟩
  · intro Y φ D g hp
    apply (h.comp g).extractList (fun y => hd (φ y)) (a := fun y => a (φ y)) (ha.comp g)
      (f := fun _ => Fin.elim0)
    · exact fun i => Fin.elim0 i
    · exact fun y j => False.elim (hp y (Nat.zero_lt_of_lt j.isLt))

theorem tableFromValues {q : (x : X) → Family (n x) (p x) (Ω.k (χ x))}
    (hn : N E n) (hd : ∀ x, PerDegree d (q x)) (hc : RCost.Center E c)
    (hv : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ i : (y : Y) → Fin (p (φ y)), N D (fun y => (i y).val) →
        Reads D (fun y => q (φ y) (i y))) (s : ℕ) :
    Sparse.Data E (fun x => snapshot s d (c x) (q x)) := by
  intro Y φ D g i hi a ha
  exact ((hv g i hi).shifted (c := fun y => c (φ y)) (hc.comp g)).extract (hn.comp g)
    (fun y j => (shift_degree _ _ _).trans (hd _ _ j)) ha

end UCost.Local

end

/-! Numerical operations on the padded pencil and inverse frames. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.Param WSlope.Param.Init
open WScaling.Polynomial

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n m : X → ℕ} {d s : ℕ}
    {M : (x : X) → Square (m x) (Ω.k (χ x))}
    {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))}
    {v : (x : X) → Fin (n x) → Ω.k (χ x)} {w : (x : X) → Frame (m x) (Ω.k (χ x))}

theorem appendRead (hn : N E n) (hv : RCost.Center E v)
    {y : (x : X) → Fin (m x) → Ω.k (χ x)} (hy : RCost.Center E y) :
    RCost.Center E (fun x => appendFun (v x) (y x)) := by
  intro Y φ D g i hi
  apply F.split (hi.lt (hn.comp g))
  · intro Z τ U e hl
    let j (z : Z) : Fin (n (φ (τ z))) := ⟨_,hl z⟩
    apply (hv (g.trans e) j (hi.comp e)).congr
    intro z
    have hj : i (τ z) = Fin.castAdd (m (φ (τ z))) (j z) := Fin.ext rfl
    simp [hj,appendFun]
  · intro Z τ U e hl
    let j (z : Z) : Fin (m (φ (τ z))) := ⟨(i (τ z)).val - n (φ (τ z)),by
      have hlt : (i (τ z)).val < n (φ (τ z)) + m (φ (τ z)) := (i (τ z)).isLt
      have := hl z
      omega⟩
    apply (hy (g.trans e) j ((hi.comp e).sub (hn.comp (g.trans e)))).congr
    intro z
    have hj : i (τ z) = Fin.natAdd (n (φ (τ z))) (j z) := by
      exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt (hl z))).symm
    simp [hj,appendFun]

theorem Coefficients.aug (ha : Coefficients E A) (hn : N E n) (hm : N E m) :
    Coefficients E (fun x => augment (A x)) := by
  intro Y φ D g l hl Z τ U e i j hi hj
  have h₁ : RCost.Center U (fun z r => A (φ (τ z)) r (i z) (j z)) :=
    fun a r hr => ha ((g.trans e).trans a) r hr (.refl _) _ _ (hi.comp a) (hj.comp a)
  have h₂ : RCost.Center U (fun z r =>
      (unitCoeff (N := m (φ (τ z))) r (i z) (j z) : Ω.k ((χ ∘ φ ∘ τ) z))) := by
    intro W σ V a r hr
    simp only [unitCoeff, Matrix.of_apply, Fin.ext_iff]
    exact F.branch (((N.combine (hm.comp (g.trans e)) (i := i) (j := j) hi hj).comp a).eq hr)
      F.one F.zero
  apply (appendRead (v := fun z r => A (φ (τ z)) r (i z) (j z))
    (y := fun z r => (unitCoeff (N := m (φ (τ z))) r (i z) (j z) : Ω.k ((χ ∘ φ ∘ τ) z)))
    (hn.comp (g.trans e)) h₁ h₂ (.refl U) (fun z => l (τ z))
    (hl.comp e)).congr
  intro z
  dsimp only
  generalize l (τ z) = r
  cases r using Fin.addCases <;> simp [appendFun,augment]

theorem frameRead (hm : N E m) (hw : RCost.Center E w) :
    Mat E (fun x => U (w x)) := by
  intro Y φ D g i j hi hj
  exact hw g _ (N.combine (hm.comp g) (i := i) (j := j) hi hj)

theorem packRead (hm : N E m) (hM : Mat E M) :
    RCost.Center E (fun x => WScaling.Polynomial.pack (M x)) := by
  intro Y φ D g i hi
  obtain ⟨hu,hv⟩ := N.decompose (hm.comp g) (m := fun y => m (φ y)) (i := i) hi
  exact hM g _ _ hu hv

theorem originRead (hm : N E m) :
    RCost.Center E (fun x => origin (m x) (Ω.k (χ x))) := packRead (M := fun _ => 1) hm Mat.one

theorem centerRead (hn : N E n) (hm : N E m) (hM : Mat E M) (hw : RCost.Center E w) :
    RCost.Center E (fun x => WSlope.Param.Init.center (n x) (M x) (w x)) := by
  exact appendRead hn (v := fun _ _ => 0) (fun _ _ _ => F.zero)
    (y := fun x => WScaling.Polynomial.pack ((U (w x))⁻¹ - M x))
    (packRead (M := fun x => (U (w x))⁻¹ - M x) hm
      (Mat.sub (A := fun x => (U (w x))⁻¹) (B := M)
      (Mat.inv (A := fun x => U (w x)) (frameRead (w := w) hm hw) hm) hM))

end UCost.Local

end

/-!
Numerical evaluation of the initial pencil, a direct construction of its
sparse snapshot, and the compact inverse response for any probe.
-/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.Param WSlope.Param.Init
open WScaling.Polynomial

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n m p : X → ℕ} {d s : ℕ}
    {M : (x : X) → Square (m x) (Ω.k (χ x))}
    {A : (x : X) → Fin (n x) → Square (m x) (Ω.k (χ x))}
    {c : (x : X) → Fin (n x) → Ω.k (χ x)} {w : (x : X) → Frame (m x) (Ω.k (χ x))}

theorem affineRead (hn : N E n) (hM : Mat E M) (hA : Coefficients E A)
    (hc : RCost.Center E c) :
    Mat E (fun x => WScaling.Polynomial.affine (M x) (A x) (c x)) := by
  intro Y φ D g i j hi hj
  apply (hM g i j hi hj).add
  apply F.sum (hn.comp g)
  intro Z τ R e l hl
  exact (hc (g.trans e) l hl).mul
    (hA (g.trans e) l hl (.refl _) _ _ (hi.comp e) (hj.comp e))

theorem pencilRead (hn : N E n) (hm : N E m) (hM : Mat E M) (hA : Coefficients E A) :
    Reads E (fun x => (pencil (M x) (A x)).det) := by
  constructor
  intro Y φ D g v hv
  simp only [eval_pencil_det]
  apply Mat.det _ (hm.comp g)
  exact affineRead (A := fun y => A (φ y)) (M := fun y => M (φ y)) (c := v)
    (hn.comp g) (hM.comp g) (hA.comp g) hv

theorem startData (hn : N E n) (hm : N E m) (hM : Mat E M) (hA : Coefficients E A)
    (ha : ∀ x i, (A x i).rank ≤ d) (hc : RCost.Center E c) (s : ℕ) :
    Sparse.Data E (fun x => observe s (startTable (p x) d (M x) (A x) (c x))) := by
  let q := fun x => WScaling.Interface.current (pencil (M x) (A x)).det (fun _ => 0) 0 (p x)
  intro Y' φ' D' g'
  refine tableFromValues (q := q) hn
    (fun x => WScaling.Interface.current_degree (pencil_degree _ _ (ha x)) _ _ _)
    (c := c) hc ?_ s g'
  intro Y φ D g i hi
  constructor
  intro Z τ R e v hv
  simp only [q,current_zero,apply_ite (MvPolynomial.eval _),map_zero]
  exact F.branch ((hi.comp e).eq (.const 0)) ((pencilRead hn hm hM hA).read (g.trans e) v hv)
    F.zero

theorem frameCost (hn : N E n) (hm : N E m) (hA : Coefficients E A)
    (ha : ∀ x i, (A x i).rank ≤ d)
    {e : (x : X) → Block s (Fin (n x))} (he : Sparse.Frame E e)
    (L : (x : X) → Blocks (A x) s d) (hw : RCost.Center E w) :
    Center E (fun x => frameSlice (L x) 1 (e x) (w x)) := by
  simp only [left_slice]
  let T := fun x i => U (w x) * A x i
  have ht : Coefficients E T := by
    intro Y φ D g i hi
    exact Mat.mul (A := fun y => U (w (φ y))) (B := fun y => A (φ y) (i y))
      (fun e => frameRead (w := w) hm hw (g.trans e)) (hm.comp g) (hA g i hi)
  have hr (x) (i) : (T x i).rank ≤ d := (Matrix.rank_mul_le_right ..).trans (ha x i)
  exact he.center (V := fun x => startTable 1 d 1 (T x) 0)
    (startData (p := fun _ => 1) (M := fun _ => 1) (A := T) (c := fun _ => 0)
      hn hm Mat.one ht hr (fun _ _ _ => F.zero) s)

end UCost.Local

end

/-! Finite numerical grid and sparse probe quantifiers. -/
noncomputable section
namespace UCost.Initial
open WSlope.Global WSlope.Param.Init UCost.Local

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n L : X → ℕ} {t a : ℕ}

export Cost.Initial (points size belongs indexed extend_eq probe_iff)

theorem extendCost {e : (x : X) → Block t (Fin (n x))} (he : Sparse.Frame E e)
    {r : (x : X) → Fin t → Ω.k (χ x)} (hr : ∀ i, F E (fun x => r x i)) :
    RCost.Center E (fun x => extendBlock (e x) (r x)) := by
  intro Y φ D g i hi
  simp only [extend_eq,Fin.ext_iff]
  exact F.sum_const fun j => F.branch (((he j).comp g).eq hi) ((hr j).comp g) F.zero

omit [Work Ω] in
theorem blocksEx (hn : N E n) {p : (x : X) → Block t (Fin (n x)) → Prop}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ e : (y : Y) → Block t (Fin (n (φ y))), Sparse.Frame D e →
        B D (fun y => p (φ y) (e y))) :
    B E (fun x => ∃ e, p x e) := by
  classical
  exact (Sparse.framesAll hn (p := fun x e => ¬p x e)
    (fun g e he => (h g e he).not)).not.congr (fun _ => by simp)

theorem probeEx (hn : N E n) (hL : N E L)
    {p : (x : X) → (Fin (n x) → Ω.k (χ x)) → Prop}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ y : (u : Y) → Fin (n (φ u)) → Ω.k (χ (φ u)), RCost.Center D y →
        B D (fun u => p (φ u) (y u))) :
    B E (fun x => ∃ z : Probe (n x) a (points (Ω.H (χ x)) (Ω.k (χ x)) (L x)), p x (point z)) := by
  simp only [probe_iff]
  apply B.ex_const
  intro i
  apply blocksEx hn
  intro Y φ D g e he
  apply B.ex_tuple (hL.comp g)
  intro Z τ U u z hz
  exact h (g.trans u) _
    (extendCost (e := fun x => e (τ x)) (r := fun x j => grid (Ω.H (((χ ∘ φ) ∘ τ) x)) (z x j).val)
      (he.comp u) (fun j => F.grid (hz j)))

end UCost.Initial

end

/-! A probe line and the first successful scalar on a finite grid. -/
noncomputable section
namespace UCost.Initial
open WSlope.Global WSlope.Param.Init UCost.Local

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n L : X → ℕ} {a : ℕ}
    {x y : (u : X) → Fin (n u) → Ω.k (χ u)}

theorem segmentCost (hx : RCost.Center E x) (hy : RCost.Center E y)
    {z : (x : X) → Ω.k (χ x)} (hz : F E z) :
    RCost.Center E (fun u => segment (x u) (y u) (z u)) :=
  fun g i hi => (hx g i hi).add ((hz.comp g).mul ((hy g i hi).sub (hx g i hi)))

export Cost.Initial (line_iff)

theorem lineEx (hn : N E n) (hL : N E L) (hx : RCost.Center E x)
    {p : (u : X) → (Fin (n u) → Ω.k (χ u)) → Prop}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ y : (u : Y) → Fin (n (φ u)) → Ω.k (χ (φ u)), RCost.Center D y →
        B D (fun u => p (φ u) (y u))) :
    B E (fun u => ∃ z : LineProbe (n u) a (points (Ω.H (χ u)) (Ω.k (χ u)) (L u)), p u (onLine (x u) z)) := by
  simp only [line_iff]
  apply B.ex hL
  intro Y φ D g i hi
  apply probeEx (hn.comp g) (hL.comp g)
    (p := fun u y => p (φ u) (segment (x (φ u)) y (grid (Ω.H (χ (φ u))) (i u).val)))
  intro Z τ U e y hy
  exact h (g.trans e) _
    (segmentCost (x := fun z => x (φ (τ z))) (y := y)
      (hx.comp (g.trans e)) hy (F.grid (hi.comp e)))

theorem pickGrid (hL : N E L) {p : (x : X) → Ω.k (χ x) → Prop}
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ t : (y : Y) → Ω.k (χ (φ y)), F D t → B D (fun y => p (φ y) (t y)))
    (hw : ∀ x, ∃ t ∈ points (Ω.H (χ x)) (Ω.k (χ x)) (L x), p x t) :
    ∃ t : (x : X) → Ω.k (χ x), F E t ∧ (∀ x, t x ∈ points (Ω.H (χ x)) (Ω.k (χ x)) (L x)) ∧ ∀ x, p x (t x) := by
  have he (x : X) : ∃ i : Fin (L x), p x (grid (Ω.H (χ x)) i.val) := by
    obtain ⟨t,ht,hp⟩ := hw x
    obtain ⟨i,rfl⟩ := indexed ht
    exact ⟨i,hp⟩
  obtain ⟨i,hi,hh⟩ := N.select hL (p := fun x i => p x (grid (Ω.H (χ x)) i.val))
    (fun e i hi => h e _ (F.grid hi)) he
  exact ⟨_,F.grid hi,fun x => belongs (Ω.H (χ x)) (Ω.k (χ x)) (i x),hh⟩

end UCost.Initial

end
