import WeightedEdmonds.Cube.OpenMoves
import WeightedEdmonds.Scaling.Parametric

/-
Permanent numerical requirements. A chosen nonzero coefficient or a
minor on the starting residue point is encoded as a common request of
threshold one. The resulting condition is equivalent to nonvanishing at
the reduced center, even for arbitrary integral lifts.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n : ℕ}

structure Guard (n : ℕ) (k : Type) [Field k] where
  I : Type
  [finite : Fintype I]
  f : I → Poly n k
  cost : I → ℕ
  degree : ∀ i, (f i).totalDegree ≤ cost i
  start : Fin n → k
  survives : ∀ i, eval start (f i) ≠ 0

attribute [instance] Guard.finite

namespace Guard

variable (g : Guard n k) (l : Series r T)

def requests (i : g.I) : WeightedCube.Carrier.Request (Fin n) K Γ where
  I := Empty
  q := MvPolynomial.map l.base (rename Sum.inl (g.f i))
  d := g.cost i
  hq _ := (degree_map_le _ _ _).trans
    ((degreeOf_le_totalDegree _ _).trans
      ((totalDegree_rename_le _ _).trans (g.degree i)))
  threshold := 1
  assigned := ∅

theorem fees :
    WeightedCube.Carrier.fees (g.requests l) = ∑ i, g.cost i := rfl

theorem at_zero (p : Poly n k) (c : Fin n → K) :
    WeightedCube.Carrier.atChart (I := Empty) ∅ c
      (MvPolynomial.map l.base (rename Sum.inl p)) =
    C (eval c (MvPolynomial.map l.base p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [WeightedCube.Carrier.atChart,WeightedCube.Table.localize]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,rename_X,map_X,eval_X]
    simp [WeightedCube.Carrier.atChart,WeightedCube.Table.localize,WeightedCube.Table.point,
      WeightedCube.Table.fill,WeightedCube.Carrier.held]

theorem met_iff (b : Fin n → u.integer) (i : g.I) :
    (g.requests l i).met (u.integer.subtype ∘ b) u ↔
      eval (r.red ∘ b) (g.f i) ≠ 0 := by
  let p := MvPolynomial.map l.constants (g.f i)
  have hm : MvPolynomial.map u.integer.subtype p = MvPolynomial.map l.base (g.f i) := by
    rw [show p = MvPolynomial.map l.constants (g.f i) from rfl,map_map,Series.base]
  have hr : MvPolynomial.map r.red p = g.f i := by
    have he : r.red.comp l.constants = RingHom.id _ := RingHom.ext l.lift
    rw [show p = MvPolynomial.map l.constants (g.f i) from rfl,map_map,he,map_id]
  change 1 ≤ Weighted.Gauss.norm u (WeightedCube.Carrier.atChart (I := Empty) ∅
    (u.integer.subtype ∘ b) (MvPolynomial.map l.base (rename Sum.inl (g.f i)))) ↔ _
  rw [at_zero,norm_C,← hm,eval_lift]
  have he := eval_lift r.red b p
  rw [hr] at he
  rw [he,r.unit]
  exact ⟨fun h => le_antisymm (eval b p).property h,fun h => h.ge⟩

theorem satisfied_iff (c : Fin n → k) :
    WeightedCube.Carrier.Satisfied (g.requests l) (l.base ∘ c) u ↔
      ∀ i, eval c (g.f i) ≠ 0 := by
  have he : r.red ∘ (l.constants ∘ c) = c := funext (fun _ => l.lift _)
  have hh : l.base ∘ c = u.integer.subtype ∘ (l.constants ∘ c) := rfl
  simp only [WeightedCube.Carrier.Satisfied,hh,g.met_iff,he]

theorem initial :
    WeightedCube.Carrier.Satisfied (g.requests l) (l.base ∘ g.start) u :=
  (g.satisfied_iff l g.start).mpr g.survives

end Guard
end WScaling.Change.Search

end

/-
A precision may be rational in the original time coordinate.  We work
at integral indices in an arbitrary stretched time coordinate.  The
state below is a mathematical model only, with support inherited
unchanged from the original polynomial.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global

variable {K k Γ U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}

def weights (h : ℕ) (p : Weight n) : Weight n := fun j => (h : ℤ) * p j

def stretch (h : ℕ) (F : Poly n k) (p : Weight n) (s : State n k) : State n k :=
  ⟨(h : ℤ)*s.mu,(h : ℤ)*s.prec,table (terms F) (weights h p) ((h : ℤ)*s.mu) ((h : ℤ)*s.prec)⟩

theorem valid (h : ℕ) (hs : Valid (terms F) p s) :
    Valid (terms F) (weights h p) (stretch h F p s) := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro e he
    unfold weights
    rw [dot_scale]
    exact mul_le_mul_of_nonneg_left (hs.1.1 e he) (Int.natCast_nonneg h)
  · obtain ⟨e,he,hm⟩ := hs.1.2
    exact ⟨e,he,by unfold weights; rw [dot_scale,hm]; rfl⟩

theorem stretch_profile (h : ℕ) (ht : T ≠ 0) (F : Poly n K) (p : Weight n) (μ : ℤ) :
    profile (T ^ h) p μ F = profile T (weights h p) ((h : ℤ)*μ) F := by
  apply MvPolynomial.ext
  intro m
  unfold weights
  rw [profile_coeff (pow_ne_zero _ ht),profile_coeff ht,dot_scale,
    ← mul_sub,zpow_mul,zpow_natCast]

variable (l : Series r T) {h : ℕ} (hh : 0 < h)

def clock (l : Series r T) (h : ℕ) (hh : 0 < h) : Series r (T ^ h) where
  constants := l.constants
  lift := l.lift
  nz := pow_ne_zero _ l.nz
  small := by rw [map_pow]; exact pow_lt_one₀ zero_le' l.small hh.ne'

theorem dataset_eq (x : Fin n → MvPolynomial U K) (σ : Fin n → Option (Fin a)) :
    (clock l h hh).dataset F p s x σ d =
      l.dataset F (weights h p) (stretch h F p s) x σ d := by
  rw [Series.dataset,Series.dataset,stretch_profile h l.nz]
  rfl

theorem power_le (l : Series r T) (U : Type) (m : ℕ) :
    ((Gauge.ofVal u).poly U) (C (T ^ m)) ≤ 1 := by
  change (Gauge.ofVal u).gauss (C (T ^ m) : MvPolynomial U K) ≤ 1
  rw [Gauge.gauss_C,Gauge.ofVal_apply,map_pow]
  exact pow_le_one₀ zero_le' l.small.le

include l in
theorem shorten {I U V : Type} {Y : I → MvPolynomial U K} {Z : I → MvPolynomial V K}
    {P m : ℕ} (hm : m ≤ h*P)
    (he : Matches ((Gauge.ofVal u).poly U) C Y ((Gauge.ofVal u).poly V) C Z ((T^h)^P)) :
    Matches ((Gauge.ofVal u).poly U) C Y ((Gauge.ofVal u).poly V) C Z (T^m) :=
  he.coarser (δ := T^(h*P-m)) (by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hm])
    (power_le l U _) (power_le l V _)

end WScaling.Change.Schedule

end

/-
Calendar of future interior samples. At r doublings remaining the
original time coordinate is z^(2^r * 2 * H!). The current interior
points have indices 2^r*(2j+1). Smaller powers of two reserve the
future samples. A doubling consumes one power of two and copies the
selected tables exactly. The number of samples is linear in r+1.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k I : Type} [Field k] [Fintype I] {n a d r H M P : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}
    {f : I → WSlope.Test (Local a d) k} {x : Fin n → k}

def frequency (H r : ℕ) := 2^r * (2*H.factorial)

theorem frequency_pos (H r : ℕ) : 0 < frequency H r :=
  Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (by decide) (Nat.factorial_pos _))

abbrev Samples (r M : ℕ) := Fin (r+1) × Fin (M+1)

def tick (H P : ℕ) (i : Samples r M) :=
  min (2^i.1.val * (2*i.2.val+1)) (frequency H r * P)

theorem tick_le (H P : ℕ) (i : Samples r M) : tick H P i ≤ frequency H r * P :=
  min_le_right _ _

theorem tick_pos (H : ℕ) (hp : 0 < P) (i : Samples r M) : 0 < tick H P i :=
  lt_min (Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)) (Nat.mul_pos (frequency_pos _ _) hp)

def Scheduled (f : I → WSlope.Test (Local a d) k) (F : Poly n k) (p : Weight n)
    (s : State n k) (x : Fin n → k) (H r M : ℕ) : Prop :=
  ∀ i : Samples r M,
    let m := tick H s.prec.toNat i
    WSlope.Global.Certified (canonical m f)
      (stateAt F (weights (frequency H r) p) (stretch (frequency H r) F p s) m d x)

end WScaling.Change.Schedule

end

/-
A precision trim is handled with the same old-score search used for a
digit. Restricting the old noisy data to the coarser radius costs no
extra comparison. A zero digit on the truncated reference state then
supplies all required finite chart witnesses.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface Weighted.Gauss

variable {K k Γ U : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {l : Series r T}
    {δ : (b : ℕ) → Block b (Fin n) → Fin n → MvPolynomial U k}

theorem noChange (p : Weight n) (m : Fin n) : change p m 0 = p := by
  funext i
  simp [change]

theorem noStep (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (hp : (d : ℤ) < s.prec) (m : Fin n) : step d m 0 s = s := by
  have ht := step_valid m hs (terms_bounded hd) (show -1 ≤ (0:ℤ) ∧ 0 ≤ (1:ℤ) by decide) hp
  rw [noChange] at ht
  have hm := minimum_unique ht.1 hs.1
  have hz : loss d m 0 s = 0 := by
    simp only [step,offset,lt_self_iff_false,if_false,sub_zero] at hm
    omega
  have hprec : (step d m 0 s).prec = s.prec := by simp [step,hz]
  have hr := ht.2
  rw [hm,hprec,← hs.2] at hr
  exact (show ∀ b c : State n k, b.mu = c.mu → b.prec = c.prec → b.rows = c.rows → b = c
    from by rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp; exact fun a b c => ⟨a,b,c⟩) _ _ hm hprec hr

theorem margin_seed (m : Fin n) (d : ℕ) : (d : ℤ) < budget n d := by
  have h : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt m.isLt)
  have he : d ≤ n*d := Nat.le_mul_of_pos_left _ h
  rw [← seed_eq,seed]
  omega

theorem Series.Family.trimmed (h : l.Family F p s d a δ)
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    {P : ℤ} (hp : (d : ℤ) < P) (hle : P ≤ s.prec) :
    l.Family F p (trim P s) d a δ := by
  have he : T ^ s.prec = T ^ P * T ^ (s.prec - P) := by
    rw [← zpow_add₀ l.nz,add_sub_cancel]
  have hsmall : u (T ^ (s.prec - P)) ≤ 1 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hle),zpow_natCast]
    exact (Gauge.ofVal u).ipow l.small.le _
  have hconst (V : Type) : ((Gauge.ofVal u).poly V) (C (T ^ (s.prec - P))) ≤ 1 :=
    ((Gauge.ofVal u).gauss_C _).le.trans hsmall
  intro b hb e
  have hh := h b hb e
  unfold Series.Prepared at hh
  refine ⟨l.raised_stage (trim_valid hs hle) hd hp,hh.labels,hh.scalar,hh.integral,?_⟩
  exact Matches.coarser hh.old he (hconst _) (hconst _)

end WScaling.Change

end

/-
A WSlope controller with a single remaining center-search interface.
The selector is called at the current stored state for a digit or cut,
and supplies the old pin charts. It receives no ground-truth support or
optimal degree. The output center and the loss are selected internally.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface Weighted.Gauss

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d : ℕ} {p : Weight n}
    {F : Poly n k} {s : State n k} {ε : ℤ} {l : Series r T} [Fintype I]

structure Setting (n : ℕ) (k : Type) where
  freeze : (b : ℕ) → Block b (Fin n) → Set (Fin n)
  origin : Fin n → k

abbrev Rows (f : I → WSlope.Test (Local a d) k) := I × Internal f

def systems (f : I → WSlope.Test (Local a d) k) (P : ℕ) := canonical P f

end WScaling.Change

end

/-
The old chart equivalence depends only on the truncated profile, even
when the chart is evaluated as a polynomial in many parameters.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface Weighted.Gauss

variable {K k Γ U I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d P : ℕ} {p p' : Weight n}
    {F F' : Poly n k} {s s' : State n k}

theorem same_polydisc (u : Valuation K Γ) (y w : I → MvPolynomial U K) (t : K)
    (h : ∀ i, ((Gauge.ofVal u).poly U) (w i) ≤ 1) :
    Matches ((Gauge.ofVal u).poly U) C (fun i => y i + C t * w i)
      ((Gauge.ofVal u).poly U) C y t := by
  have he : noise C (fun i => y i + C t * w i) t =
      (shift w).comp (noise C y t) := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · simp only [RingHom.comp_apply,noise_C,shift_C]
    · simp only [RingHom.comp_apply,noise_X,map_add,map_mul,shift_X,shift_C]
      ring
  intro f
  rw [disc,disc,he,RingHom.comp_apply]
  exact ((Gauge.ofVal u).poly U).shift_eq h _

theorem close_polydisc (u : Valuation K Γ) (y z : I → MvPolynomial U K)
    {t : K} (ht : t ≠ 0)
    (h : ∀ i, (Gauge.ofVal u).gauss (z i - y i) ≤ u t) :
    Matches ((Gauge.ofVal u).poly U) C z ((Gauge.ofVal u).poly U) C y t := by
  let w := fun i => C t⁻¹ * (z i - y i)
  have he : z = fun i => y i + C t * w i := by
    funext i
    rw [show w i = C t⁻¹ * (z i - y i) from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,one_mul,
      add_sub_cancel]
  have hw (i) : ((Gauge.ofVal u).poly U) (w i) ≤ 1 := by
    change Weighted.Gauss.norm u (C t⁻¹ * (z i-y i)) ≤ 1
    rw [norm_C_mul,u.map_inv]
    exact (mul_le_mul' le_rfl (h i)).trans_eq (inv_mul_cancel₀ (u.pos_iff.mpr ht).ne')
  rw [he]
  exact same_polydisc _ _ _ _ hw

end WScaling.Change

end

/-
A successful numerical search on any polynomial congruent to the
current truncated lift suffices. No coefficient outside the represented
precision is seen by the controller.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global
open WeightedCube.Carrier

variable {K k Γ I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n b d : ℕ}
    {p : Weight n} {s : WScaling.State n k} {F : Poly n k}

theorem data_close {G H : Poly n K} {t : K} (ht : t ≠ 0)
    (h : Weighted.Gauss.norm u (G-H) ≤ u t)
    (B : Finset (I →₀ ℕ)) (e : I → Fin n) (σ : Fin n → Option I)
    (z : Fin n → Poly n K) (hz : ∀ i, ((Gauge.ofVal u).poly (Fin n)) (z i) ≤ 1) :
    Matches ((Gauge.ofVal u).poly (Fin n)) C (chartData B e σ C z G)
      ((Gauge.ofVal u).poly (Fin n)) C (chartData B e σ C z H) t := by
  apply close_polydisc u _ _ ht
  intro i
  cases i with
  | inl j =>
    simp only [chartData,raw,Sum.elim_inl,sub_self]
    exact ((Gauge.ofVal u).poly (Fin n)).zero.le.trans zero_le'
  | inr m =>
    simp only [chartData,raw,Sum.elim_inr]
    rw [← coeff_sub,← map_sub]
    apply (((Gauge.ofVal u).poly (Fin n)).coeff_le _ _).trans
    exact (chart_bound (Gauge.ofVal u) _ C (fun a => ((Gauge.ofVal u).gauss_C a).le)
      _ hz _ _).trans h

theorem from_endpoint (l : Series r T)
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (hp : (d : ℤ) < s.prec)
    (e : Block b (Fin n)) (R : Finset (Fin n)) (θ : Fin n → k)
    (G : Poly n K)
    (hg : Weighted.Gauss.norm u (G-profile T p s.mu (MvPolynomial.map l.base F)) ≤
      u (T ^ s.prec))
    (h : ∀ f : MvPolynomial (WeightedCube.Carrier.Rows (labels e) d ⊕ ↥(labels e)) K,
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy
        (samples (labels e) R d (l.base ∘ θ) G) (T ^ s.prec)) f) =
      Weighted.Gauss.norm u (aeval (Weighted.Gauss.noisy
        (samples (labels e) Finset.univ d (l.base ∘ θ) G) (T ^ s.prec)) f)) :
    (Time.model k).Prepared F p s d e (blockLabels e) (pin (frozen R) θ) := by
  apply Series.Prepared.canonical (l := l) _ hs hd
  refine ⟨l.raised_stage hs hd hp,blockLabels_spec e,(Gauge.ofVal u).gauss_C,
    l.liftChart_integral _,?_⟩
  have hm := unshift l e d R θ G (T ^ s.prec) (by
    intro f
    rw [gauss_noisy,gauss_noisy]
    exact h f)
  have ha := data_close (zpow_ne_zero _ l.nz) hg (box (Fin b) d) e (blockLabels e)
  have hx := ha X (Gauge.ofVal u).gauss_X
  have hy := ha _ (l.liftChart_integral (pin (frozen R) θ))
  exact fun f => (hx f).symm.trans ((hm f).trans (hy f))

end WScaling.Change.Search

end

/-
Uniform existence of a sparse, score-preserving selector on stored
tables. The proof chooses an arbitrary realization of each table and
uses invariance to obtain all realizations. This is an existence theorem,
and does not implement the deterministic improvement search.
-/

noncomputable section
namespace WScaling.Change
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface Weighted.Gauss

variable {k I : Type} [Field k] [Infinite k] [DecidableEq k] [Fintype I] [DecidableEq I]
    {n a d : ℕ} {F : Poly n k} {f : I → WSlope.Test (Local a d) k}

def Explains (f : I → WSlope.Test (Local a d) k) (b : Stored n a d (Rows f) k)
    (F : Poly n k) (p : Weight n) (s : State n k) : Prop :=
  (∀ i, degreeOf i F ≤ d) ∧ Valid (terms F) p s ∧
    Strong (systems f) F p s b ∧ (d : ℤ) < s.prec

end WScaling.Change

end
