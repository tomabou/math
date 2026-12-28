import WeightedEdmonds

/-!
# An explicit optimal exponent and a small exposing functional

An optimal coordinate vector arising in the strong walk is already the
exponent vector of a monomial in the support. The perturbed objective
makes this monomial the unique maximizer. We return both vectors with
the degree, using no digit packing.
-/
noncomputable section
namespace Isolation.Expose
open Cost RCost WScaling WScaling.Polynomial MvPolynomial
variable {K : Type} [Field K] {n m d : ℕ} {g : Poly n K}
    {w v u : Weight n}

abbrev Answer (n : ℕ) := Option (Mon n × Weight n)

def exponent (a : Mon n) : Weight n := fun i => (a i : ℤ)

def value (w : Weight n) : Answer n → Option ℤ
  | none => none
  | some (a,_) => some (dot w a)

def encode (K : Type) (w : Weight n) (z : Answer n) : Val K :=
  .pair (output K (value w z))
    (match z with
      | none => .nat 0
      | some (a,q) => .pair (vector K (exponent a)) (vector K q))

def budget (n m d : ℕ) := cap n d + 1 + Strong.spanAll n m + d + 1

def Valid (d m : ℕ) (g : Poly n K) (w : Weight n) (z : Answer n) : Prop :=
  Degree (weight w g) (value w z) ∧
    match z with
    | none => g = 0
    | some (a,q) => a ∈ g.support ∧ narrow (budget n m d) q ∧
        (∀ b ∈ g.support, dot w b ≤ dot w a) ∧
        (∀ b ∈ g.support, b ≠ a → dot q b < dot q a)

def Returns (d m : ℕ) (g : Poly n K) (w : Weight n) (out : Val K) :=
  ∃ z, out = encode K w z ∧ Valid d m g w z

theorem terminal (hg : g ≠ 0) (hd : ∀ i, degreeOf i g ≤ d)
    (hs : Good g d v (cap n d + 1) u) : ¬Can g d v u := by
  intro hc
  have low := hs.2.2 hc
  have high := ceiling hg hd v u
  omega

theorem optimal (hg : g ≠ 0) (hm : g.totalDegree ≤ m) (hd : ∀ i, degreeOf i g ≤ d)
    (hp : Preserves w v m) (hn : narrow (Strong.spanAll n m) v)
    (hs : Good g d v (cap n d + 1) u) :
    ∃ a : Mon n, u = exponent a ∧ Valid d m g w (some (a,askAt d v u)) := by
  have h := terminal hg hd hs
  obtain ⟨a,ha,he,_⟩ := peak hg (askAt d v u)
  have eq := matchCoord hg hd h ha he
  have hw := transferred hm hp ha (priority hg hd hs.2.1 ha he)
  refine ⟨a,funext eq,hw,ha,query_bits hn hs.1,?_,?_⟩
  · intro b hb
    have ht : top g w = dot w a := Option.some.inj (degree_unique (is_degree hg w) hw)
    exact (major hg w hb).trans ht.le
  · intro b hb hn'
    rw [he]
    apply lt_of_le_of_ne (major hg _ hb)
    intro hb'
    apply hn'
    apply Finsupp.ext
    intro i
    exact Int.ofNat_inj.mp ((matchCoord hg hd h hb hb' i).symm.trans (eq i))

end Isolation.Expose

end

/-! The successful walk has an explicit output for all three
components. The empty support branch returns the zero flag. -/
noncomputable section
namespace Isolation.Expose
open UCost WScaling WScaling.Polynomial
open scoped Classical
open _root_.RCost (narrow output Degree vector)
open UCost.RCost (Access)
variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n m : X → ℕ} {g : (x : X) → Poly (n x) (S.K (χ x))}
    {v w : (x : X) → Weight (n x)} {d : ℕ}

set_option maxHeartbeats 550000 in
theorem solve (hn : N E n) (hm : N E m) (hw : Access E w) (hv : Access E v)
    (hp : ∀ x, WScaling.Preserves (w x) (v x) (m x))
    (hl : ∀ x, narrow (_root_.RCost.Strong.spanAll (n x) (m x)) (v x))
    (ht : ∀ x, (g x).totalDegree ≤ m x) (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (h : Ask E g) :
    HasRun E (fun x => Returns d (m x) (g x) (w x)) := by
  apply HasRun.split h.nz
  · intro Y σ D e hg
    obtain ⟨u,hu,hs⟩ := walk (h.comp e) hg (hn.comp e) (Access.comp hv e)
      ((_root_.RCost.Strong.spanAll_cost hn hm).comp e) (fun _ => hl _) d
    have hr := I.sum (hn.comp e) (a := fun y i => w (σ y) i * u y i)
      fun f i hi => (hw (e.trans f) i hi).mul (hu f i hi)
    have hc := (cap_cost (hn.comp e) d).add (.const 1)
    have hq : Access D (fun y => askAt d (v (σ y)) (u y)) :=
      fun f i hi => (((hc.cast.comp f).mul (hv (e.trans f) i hi)).add (hu f i hi))
    have code := ((P.lit 1).pair hr.code).pair
      ((Access.array hu (hn.comp e)).pair (Access.array (w := fun y => askAt d (v (σ y)) (u y)) hq (hn.comp e)))
    refine ⟨_,code,?_⟩
    intro y
    obtain ⟨a,eq,ha⟩ := optimal (hg y) (ht _) (hd _) (hp _) (hl _) (hs y)
    refine ⟨_,?_,ha⟩
    simp only [encode,value,output,eq,dot_sum,exponent,Function.comp_apply]
  · intro Y σ D e h0
    refine ⟨_,((P.lit 0).pair (I.const 0).code).pair (P.lit 0),?_⟩
    intro y
    have hg := not_ne_iff.mp (h0 y)
    exact ⟨none,rfl,(weight_nil ..).mpr hg,hg⟩

end Isolation.Expose

end

/-!
# Adaptive reuse of a shared degree program

Fix the initial degree program and its arithmetic and peak exponents.
A test instance specifies a field, its height convention, and an actual
pencil. The degree guarantee can be used at every reweighting, including
ones that depend on all previous answers. A diagonal argument gives a
single program valid for all instances from programs that work on each
small family. None of the instance indices is passed as data.
-/
noncomputable section
namespace Cost.Review
open RCost WScaling WScaling.Polynomial Transport

abbrev Candidate := Prog × ℕ × ℕ

theorem simultaneous {A : Type 1} {P : A → Candidate → Prop}
    (h : ∀ s : Candidate → A, ∃ a, ∀ i, P (s i) a) : ∃ a, ∀ s, P s a := by
  by_contra! bad
  choose s hs using bad
  obtain ⟨a,ha⟩ := h s
  exact hs a (ha a)

def StrongRatBound {K : Type} [Field K] {d : ℕ} (p : Prog) (t : ℕ) (H : K → ℕ) (x : Raw d K) :=
  (p.run H (Strong.input x)).peak ≤ (x.bits H + 2)^t

structure Source (d : ℕ) (p : Prog) (t : ℕ) where
  K : Type
  field : Field K
  H : K → ℕ
  x : Raw d K
  peak : ∀ y : Raw d K, StrongRatBound p t H y

attribute [instance] Source.field

variable {d c t : ℕ} {p : Prog} {I : Type} (s : I → Source d p t)

def spec : UCost.Spec :=
  ⟨I,fun i => (s i).K,fun _ => inferInstance,
    fun i => (s i).H,fun i => (s i).K,fun _ => inferInstance,False⟩

def env : UCost.Env (spec s) id where
  data i := Strong.input (s i).x
  size i := (s i).x.n + (s i).x.m
  bits i := (s i).x.bits (s i).H
  le i := by unfold Raw.bits Raw.size; omega
  fiber _ h := h.elim
  fit := ⟨1,fun _ => by rw [pow_one]; exact Strong.input_le _ _⟩

theorem n_cost : UCost.N (env s) (fun i => (s i).x.n) :=
  ⟨(UCost.P.input _).fst,(UCost.Small.self _).mono fun _ => Nat.le_add_right ..⟩

theorem m_cost : UCost.N (env s) (fun i => (s i).x.m) :=
  ⟨(UCost.P.input _).snd.fst,(UCost.Small.self _).mono fun _ => Nat.le_add_left ..⟩

theorem original :
    UCost.P (env s) (fun i => vector (s i).K (s i).x.w) :=
  (UCost.P.input _).snd.snd.fst

theorem access : UCost.RCost.Access (env s) (fun i => (s i).x.w) :=
  RCost.vector_access (original s)

def determinant (i : I) : Poly (s i).x.n (s i).K :=
  (pencil (s i).x.C (s i).x.A).det

theorem packed {Y : Type} {σ : Y → I} {D : UCost.Env (spec s) (id ∘ σ)}
    (e : UCost.From (env s) σ D) {v : (y : Y) → Weight (s (σ y)).x.n}
    (hv : UCost.RCost.Access D v) :
    UCost.P D (fun y => Strong.input (Strong.reweight (s (σ y)).x (v y))) :=
  ((n_cost s).comp e).code.pair (((m_cost s).comp e).code.pair
    ((UCost.RCost.Access.array hv ((n_cost s).comp e)).pair
      ((UCost.P.input (env s)).snd.snd.snd.comp e)))

end Cost.Review

end

/-! Adaptive deterministic degree calls in an arbitrary small family. -/
noncomputable section
namespace Cost.Review
open RCost WScaling WScaling.Polynomial Transport
variable {d c t : ℕ} {p : Prog} {I : Type} (s : I → Source d p t)

theorem invocation (hp : ∀ K : Type, ∀ [Field K], ∀ y : Raw d K, StrongCorrect p c t y)
    (i : I) (x : Raw d (s i).K) :
    ∃ z, (p.run ((spec s).H i) (Strong.input x)).out = output (s i).K z ∧
      Degree (weightedPencil x.C x.A x.w).det z ∧
      (p.run ((spec s).H i) (Strong.input x)).time ≤ (x.n+x.m+2)^c ∧
      (p.run ((spec s).H i) (Strong.input x)).peak ≤ (x.bits (s i).H + 2)^t := by
  obtain ⟨z,ho,hz,hc,_⟩ := hp (s i).K x
  have he := Trace.invariant ((spec s).H i) (fun _ => 0) p (Strong.input x)
  exact ⟨z,he.1.trans ho,hz,he.2.le.trans hc,(s i).peak x⟩

theorem ask (hp : ∀ K : Type, ∀ [Field K], ∀ y : Raw d K, StrongCorrect p c t y) :
    Isolation.Ask (env s) (determinant s) := by
  intro Y σ D e v b hv hb small
  let y (j : Y) := Strong.reweight (s (σ j)).x (v j)
  have ha : UCost.P D (fun j => Strong.input (y j)) := packed s e hv
  have hs : UCost.Small D (fun j => (y j).n + (y j).m + 2) :=
    ((UCost.Small.self _).comp e).add (.const 2)
  have hw : UCost.Bits D (fun j => (y j).bits (s (σ j)).H + 2) := by
    apply (((UCost.Bits.self _).comp e).add (hb.small.bits.add (.const 3))).mono
    intro j
    have hh : nb (norm (v j)) ≤ b j + 1 :=
      nb_of_le (norm_le _ (fun i => (small j i).le))
    simp only [env,y,Strong.reweight,Raw.bits,Raw.size,Raw.header,Raw.peak]
    omega
  choose z hz hd ht hu using fun j => invocation s hp (σ j) (y j)
  refine ⟨z,?_,?_⟩
  · exact (ha.invoke p ((hs.pow c).mono ht) ((hw.pow t).mono hu)).congr hz
  · intro j
    unfold determinant
    rw [weight_pencil_det]
    exact hd j

open Isolation.Expose

set_option maxHeartbeats 550000 in
theorem exposing (s : I → Source d p t)
    (hp : ∀ K : Type, ∀ [Field K], ∀ y : Raw d K, StrongCorrect p c t y) :
    UCost.HasRun (env s) (fun i => Returns d (s i).x.m (determinant s i) (s i).x.w) := by
  obtain ⟨v,hv,hproof⟩ := Strong.compress (S := spec s) (E := env s)
    (w := fun i => (s i).x.w) (Strong.shortMachine _)
    (n_cost s) (m_cost s) (access s)
  exact solve (S := spec s) (X := I) (E := env s)
    (n := fun i => (s i).x.n) (m := fun i => (s i).x.m) (g := determinant s)
    (w := fun i => (s i).x.w) (v := v) (n_cost s) (m_cost s)
    (access s) hv
    (fun i => (hproof i).1) (fun i => (hproof i).2) (fun i => pencil_total (s i).x.C (s i).x.A)
    (fun i j => (degree_le_rank (s i).x.C (s i).x.A j).trans ((s i).x.rk j)) (ask s hp)

end Cost.Review

end

/-!
# One strong program returning a leading exponent and an isolating direction

The same program works in all characteristics, on unrestricted signed
weights, with a polynomial rational peak. The exposing functional has
a dimension-only binary length bound, even when the input weights
have arbitrarily long binary representations.
-/
noncomputable section
namespace Isolation.Expose
open Cost RCost WScaling WScaling.Polynomial Cost.Transport
variable {K : Type} [Field K] {d : ℕ}

def Correct (p : Prog) (c t : ℕ) (x : Raw d K) : Prop :=
  Returns d x.m (pencil x.C x.A).det x.w (p.run (fun _ => 0) (Strong.input x)).out ∧
    (p.run (fun _ => 0) (Strong.input x)).time ≤ (x.n+x.m+2)^c ∧
    (p.run (fun _ => 0) (Strong.input x)).peak ≤ (x.size+2)^t

def Uniform (d : ℕ) : Prop :=
  ∃ (p : Prog) (c t : ℕ), (∀ (K : Type) [Field K], ∀ x : Raw d K, Correct p c t x) ∧
    ∀ x : Raw d ℚ, StrongRatPeak p t x

variable {p : Prog} {t c : ℕ}

def check (s : Review.Source d p t) (a : Review.Candidate) : Prop :=
  Returns d s.x.m (pencil s.x.C s.x.A).det s.x.w
      (a.1.run s.H (Strong.input s.x)).out ∧
    (a.1.run s.H (Strong.input s.x)).time ≤ (s.x.n+s.x.m+2)^a.2.1 ∧
    (a.1.run s.H (Strong.input s.x)).peak ≤ (s.x.bits s.H+2)^a.2.2

theorem family (hp : ∀ (K : Type) [Field K] (x : Raw d K), StrongCorrect p c t x)
    (s : Review.Candidate → Review.Source d p t) :
    ∃ a, ∀ i, check (s i) a := by
  obtain ⟨_,⟨q,hq,⟨r,hr⟩,⟨u,hu⟩⟩,hv⟩ := Review.exposing s hp
  refine ⟨⟨q,r,u⟩,?_⟩
  intro i
  obtain ⟨z,eq,hz⟩ := hv i
  exact ⟨⟨z,(hq i).trans eq,hz⟩,hr i,hu i⟩

theorem strong (d : ℕ) : Uniform d := by
  obtain ⟨p,c,t,h,hq⟩ := UFast.strong d
  obtain ⟨⟨q,r,u⟩,hs⟩ := Review.simultaneous (P := check) (family h)
  refine ⟨q,r,u,?_,?_⟩
  · intro L _ x
    have hw (y : Raw d L) : Review.StrongRatBound p t (fun _ => 0) y := by
      obtain ⟨_,_,_,_,ht⟩ := h L y
      unfold Review.StrongRatBound
      rw [plain_bits]
      exact ht
    obtain ⟨a,b,k⟩ := hs ⟨L,inferInstance,fun _ => 0,x,hw⟩
    exact ⟨a,b,by rw [← plain_bits x]; exact k⟩
  · intro x
    exact (hs ⟨ℚ,inferInstance,Rational.height,x,hq⟩).2.2

end Isolation.Expose

end

/-!
# Strong chronological bounds for the witness program

The physical input is precisely the signed pencil, with no extra
weight-width header. The program returns the same degree format in
the first projection. On a nonzero instance the second projection
holds the exponent and a small integer functional exposing that
monomial uniquely.
-/
noncomputable section
namespace Isolation.Expose
open Cost RCost WScaling WScaling.Polynomial MvPolynomial WeightedEdmonds
variable {K : Type} [Field K] {n m d c t : ℕ} {p : Prog}

theorem degree {x : Raw d K} {z : Answer x.n}
    (h : Valid d x.m (pencil x.C x.A).det x.w z) :
    Degree (weightedPencil x.C x.A x.w).det (value x.w z) := by
  rw [← weight_pencil_det]
  exact h.1

theorem initial_form {g : Poly n K} {w q : Weight n} {a : Mon n}
    (h : Valid d m g w (some (a,q))) :
    coeff a (weight w g (dot w a)) ≠ 0 ∧
      Degree (weight q g) (some (dot q a)) ∧
      weight q g (dot q a) = monomial a (coeff a g) := by
  obtain ⟨ha,_,_,hu⟩ := h.2
  have hg := support_nonempty.mp ⟨a,ha⟩
  have ht : top g q = dot q a := by
    obtain ⟨b,hb,he,_⟩ := peak hg q
    by_cases eq : b = a
    · exact eq ▸ he.symm
    · exact False.elim ((hu b hb eq).not_ge ((major hg q ha).trans he.ge))
  refine ⟨?_,ht ▸ is_degree hg q,?_⟩
  · simpa only [weight_coeff,if_true] using mem_support_iff.mp ha
  · ext b
    rw [weight_coeff,coeff_monomial]
    by_cases hba : b = a
    · simp only [hba,if_true]
    · by_cases hb : b ∈ g.support
      · simp only [if_neg (hu b hb hba).ne,if_neg (Ne.symm hba)]
      · simp only [notMem_support_iff.mp hb,ite_self,if_neg (Ne.symm hba)]

/-- One field-uniform program returns both witness vectors and the optimal degree.
The time and bit bounds refer to that program's actual execution. -/
theorem chronological (d : ℕ) :
    ∃ (p : Prog) (c t : ℕ),
      (∀ (K : Type) [Field K] (x : Raw d K),
        let run := Trace.execute p (Strong.input x)
        Returns d x.m (pencil x.C x.A).det x.w run.out ∧
        run.events.length ≤ (x.n+x.m+2)^c ∧ run.Safe ∧
        ∀ e ∈ run.events, e.height (fun _ => 0) ≤ (x.size+2)^t) ∧
      (∀ x : Raw d ℚ,
        let run := Trace.execute p (Strong.input x)
        scalarBits run.out ≤ (inputBits x+2)^t ∧
        ∀ e ∈ run.events, scalarBits e.arg ≤ (inputBits x+2)^t ∧
          scalarBits e.result ≤ (inputBits x+2)^t) := by
  obtain ⟨p,c,t,hp,hq⟩ := strong d
  refine ⟨p,c,t+3,?_,?_⟩
  · intro K _ x
    obtain ⟨hv,ht,hb⟩ := hp K x
    rw [← Cost.Transport.plain_bits x] at hb
    have h := measured p x (fun _ => 0) (Nat.zero_le _) hb
    refine ⟨h.out.symm ▸ hv,h.time.le.trans ht,Trace.execute_safe p _,?_⟩
    intro e he
    have hw := h.fits e he
    rw [Cost.Transport.plain_bits] at hw
    exact hw.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro x
    have h := measured p x Rational.height Rational.height_zero (hq x)
    refine ⟨rational_measure x h.value,?_⟩
    intro e he
    have hb := h.fits e he
    exact ⟨rational_measure x ((le_max_left ..).trans hb),
      rational_measure x ((le_max_right ..).trans hb)⟩

end Isolation.Expose

end

#print axioms Isolation.Expose.chronological
#print axioms Isolation.Expose.initial_form
