import WeightedEdmonds.Search.Checks
import WeightedEdmonds.Search.Guards
import WeightedEdmonds.Tables.Implementation

noncomputable section
namespace UFast
open Fast Cost.Integral WSlope.Global WScaling.Change
open scoped Classical
variable {k : Type} [Field k] {n a d ℓ P m : ℕ}

theorem stamp_irrel {A : Type} [Fintype A] {r t : DecidableEq A}
    (sys : System a d A k) (Z : Panel n P a d k) (v : Fin m → Row n k) (b : ℕ)
    (y : Row n k) :
    @stamp k A _ _ n a d P m r sys Z v b y ↔ @stamp k A _ _ n a d P m t sys Z v b y := by
  rw [Subsingleton.elim r t]

theorem stamp_eq (r : Family a d ℓ) (hr : active k r)
    (Z : Panel n P a d k) (v : Fin m → Row n k) (y : Row n k) :
    stamp (canonical P (specialize k r)) Z v (effort (specialize k r)) y ↔
      stamp (uniform P r k) Z v (weight r) y := by
  rw [effort,canonical_degree r hr]
  unfold Address
  rw [uniform,← stable_cover r hr]
  rfl

theorem fee_eq (r : Family a d ℓ) (hr : active k r) :
    fee (specialize k r) n =
    Fintype.card (WSlope.Missing (Known a d)) * (weight r * (n*d)) +
      Fintype.card (Address r) * (weight r * (n*d)) := by
  unfold fee WSlope.Param.blockCost
  rw [canonical_degree r hr,card_address r hr]

end UFast

end

noncomputable section
namespace UFast
open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}

open WSlope WSlope.Global WSlope.LocalEval Fast
variable {A : Type} [Fintype A] {a d ℓ : ℕ} {P b : X → ℕ}
  {Z : (x : X) → Panel (n x) (P x) a d (S.k (χ x))}
  {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}
  {tests : (i : S.I) → A → Test (Local a d) (S.k i)} {peers : A → List A}
  {ord : X → A → ℕ} {z : (x : X) → Row (n x) (S.k (χ x))}

def PanelRead (E : Env S χ) (Z : (x : X) → Panel (n x) (P x) a d (S.k (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ y : (i : Y) → Row (n (σ i)) (S.k (χ (σ i))), UCost.RCost.Center D y →
      UCost.Local.Center D (fun i => Z (σ i) (y i))

theorem PanelRead.comp (h : PanelRead E Z) (g : From E σ D) :
    PanelRead D (fun i => Z (σ i)) :=
  fun t => h (g.trans t)

theorem PanelRead.order (h : PanelRead E Z) (hp : N E P) (hv : ListAccess E v)
    (hf : UCost.Local.Rules E tests ℓ) (peers : A → List A)
    (hb : N E b) (i : A) :
    N E (fun x => orderAt ⟨tests (χ x),peers,b x⟩ (Z x) (v x) i) := by
  unfold orderAt
  apply N.first (hb.add (.const 1))
  intro Y σ D e j hj
  apply B.ex (hv.size.comp e)
  intro U τ V g u hu
  let l := e.trans g
  have hZ := h l (fun i => v (σ (τ i)) (u i)) (hv.get l u hu)
  apply B.ex_const
  intro r
  apply (B.const (r ∈ peers i)).and
  have he (i : S.I) {P : ℕ} {s : Slice P (Local a d) (S.k i)} := center_nonzero (s := s) (hf.degree i r)
  simp only [he]
  apply B.ex_const
  intro t
  exact (UCost.Local.centerCost (hp.comp l) hZ ((hf.law r).comp l) (hj.comp g) _).ne F.zero

omit [Fintype A] in
theorem raw_det (h : PanelRead E Z) (hp : N E P) (hf : UCost.Local.Rules E tests ℓ)
    (ho : ∀ i, N E (fun x => ord x i)) (u : Token a d A ℓ) (hy : UCost.RCost.Center E z) :
    B E (fun x => (jac (Z x (z x)) (tests (χ x)) (ord x) u.1).det ≠ 0) :=
  UCost.Local.eligibleCost hp (h (.refl E) z hy) hf.law ho u.1

theorem PanelRead.accepts (h : PanelRead E Z) (hp : N E P)
    (hf : UCost.Local.Rules E tests ℓ) (peers : A → List A) (b : X → ℕ)
    (ho : ∀ i, N E (fun x => ord x i)) (u : Token a d A ℓ) (hy : UCost.RCost.Center E z) :
    B E (fun x => Fast.accepts ⟨tests (χ x),peers,b x⟩ (Z x) (ord x) u (z x)) := by
  apply (raw_det h hp hf ho u hy).and
  apply B.all_const
  intro i
  exact (B.const ((u.2 i).1 ∈ peers i)).and
    ((UCost.Local.centerCost hp (h (.refl E) z hy) (hf.law (u.2 i).1) (ho (u.2 i).1)
      (WSlope.box _ ℓ (u.2 i).2)).ne F.zero)

variable [DecidableEq A]

theorem PanelRead.stamp (h : PanelRead E Z) (hp : N E P) (hv : ListAccess E v)
    (hf : UCost.Local.Rules E tests ℓ) (peers : A → List A) (hb : N E b) (hy : UCost.RCost.Center E z) :
    B E (fun x => Fast.stamp ⟨tests (χ x),peers,b x⟩ (Z x) (v x) ℓ (z x)) := by
  let ord (x : X) := orderAt ⟨tests (χ x),peers,b x⟩ (Z x) (v x)
  have ho := h.order hp hv hf peers hb
  have test (w : Token a d A ℓ) :
      B E (fun x => ∃ j, Fast.accepts ⟨tests (χ x),peers,b x⟩ (Z x) (ord x) w (v x j)) := by
    apply B.ex hv.size
    intro Y σ D e j hj
    exact PanelRead.accepts (Z := fun i => Z (σ i)) (ord := fun i => ord (σ i))
      (z := fun i => v (σ i) (j i)) (h.comp e) (hp.comp e) (hf.comp e) peers (fun i => b (σ i))
      (fun i => (ho i).comp e)
      w (hv.get e j hj)
  unfold Fast.stamp
  apply B.ex_const
  intro w
  apply B.and _ (h.accepts hp hf peers b ho w hy)
  apply (test w).and
  exact B.all_const (fun u => (test u).imp (.const _))

end UFast

end

noncomputable section
namespace UFast
open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}

open WSlope.Global Fast
variable {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
  {s : (x : X) → State (n x) (S.k (χ x))} {q P M : X → ℕ}
  {a d : ℕ} {e : (x : X) → Block a (Fin (n x))}
  {r : (x : X) → Pair (M x)}

theorem Bundle.resample (h : Bundle E g p s) (hq : N E q) (hq' : ∀ x, 0 < q x)
    (hle : ∀ x, P x ≤ q x * (s x).prec.toNat) :
    Oracle E (fun x => current (g x) (weights (q x) (p x)) ((q x : ℤ)*(s x).mu) (P x)) := by
  intro Y σ D z b hb i hi
  have hr := hq.comp z
  apply F.split ((hi.mod hr).eq (.const 0))
  · intro Z τ U l ht
    let j := fun y => shrinkIndex (hq' (σ (τ y))) (hle _) (i (τ y))
    apply (h.eval (z.trans l) (fun y => b (τ y)) (fun t => hb (l.trans t))
      j ((hi.div hr).comp l)).congr
    intro y
    dsimp only
    rw [resample_eq _ _ _ (hq' _) (hle _) _ (ht y)]
  · intro Z τ U l ht
    apply F.zero.congr
    intro y
    dsimp only
    rw [resample_zero _ _ _ (hq' _) (hle _) _ (ht y),map_zero]

theorem Bundle.panel (h : Bundle E g p s) (hn : N E n)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hq : N E q) (hq' : ∀ x, 0 < q x) (hle : ∀ x, P x ≤ q x * (s x).prec.toNat)
    (he : UCost.Sparse.Frame E e) :
    PanelRead E (fun x => Fast.panel (g x) (weights (q x) (p x))
      (stretch (q x) (g x) (p x) (s x)) (P x) d (e x)) := by
  intro Y σ D l y hy
  apply UCost.Sparse.Frame.center (he.comp l)
    (V := fun z => stateAt (g (σ z)) (weights (q (σ z)) (p (σ z)))
      (stretch (q (σ z)) (g (σ z)) (p (σ z)) (s (σ z))) (P (σ z)) d (y z))
  exact Oracle.sparse (c := y)
    (q := fun z => current (g (σ z)) (weights (q (σ z)) (p (σ z)))
      ((q (σ z) : ℤ) * (s (σ z)).mu) (P (σ z)))
    (fun t => h.resample hq hq' hle (l.trans t)) (hn.comp l)
    (fun z => current_degree (hd _) _ _ _) hy a

end UFast

end

noncomputable section
namespace UFast
open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}

open WSlope.Global Fast
variable {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
  {s : (x : X) → State (n x) (S.k (χ x))} {q P M : X → ℕ}
  {a d : ℕ} {e : (x : X) → Block a (Fin (n x))}
  {r : (x : X) → Pair (M x)}
open Cost.Integral
variable {ℓ : ℕ} {f : Cost.Integral.Family a d ℓ}
  {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}
  {z : (x : X) → Row (n x) (S.k (χ x))}
  {i : (x : X) → Jobs a (n x) (M x)}

structure JobRead (E : Env S χ) (i : (x : X) → Jobs a (n x) (M x)) : Prop where
  first : N E (fun x => (i x).1.1.val)
  second : N E (fun x => (i x).1.2.val)
  block : UCost.Sparse.Frame E (fun x => (i x).2)

omit [Work S] in
theorem all_jobs {R : (x : X) → Jobs a (n x) (M x) → Prop}
    (hn : N E n) (hm : N E M)
    (ht : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Jobs a (n (σ y)) (M (σ y)), JobRead D i →
        B D (fun y => R (σ y) (i y))) : B E (fun x => ∀ i, R x i) := by
  simp only [Fast.Jobs,Fast.Pair,Prod.forall]
  apply B.all hm
  intro Y σ D u i hi
  apply B.all (hm.comp u)
  intro Z τ V b j hj
  apply UCost.Sparse.framesAll (hn.comp (u.trans b))
  intro W φ U l e he
  exact ht ((u.trans b).trans l) (fun t => ((i (τ (φ t)),j (φ t)),e t))
    ⟨hi.comp (b.trans l),hj.comp l,he⟩

def Stable (S : Spec) (f : Cost.Integral.Family a d ℓ) : Prop :=
  ∀ i, active (S.k i) f

theorem Bundle.marks (h : Bundle E g p s) (hn : N E n)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hf : Stable S f) (hv : ListAccess E v) (hi : JobRead E i) (hz : UCost.RCost.Center E z) :
    B E (fun x => Fast.marks (specialize (S.k (χ x)) f)
      (g x) (p x) (s x) (v x) (i x) (z x)) := by
  have hq : N E (fun x => rate (i x).1) := hi.first.add (.const 1)
  let P x := span (s x).prec.toNat (i x).1
  have ht : N E P := (hi.second.add (.const 1)).min (hq.mul h.prec)
  have hb : N E (fun x => (uniform (P x) f (S.k (χ x))).bound) :=
    ((N.const (Cost.Integral.weight f)).mul ht).congr fun x => (uniform_bound _ _ (hf _)).symm
  let Z x := Fast.panel (g x) (weights (rate (i x).1) (p x))
      (stretch (rate (i x).1) (g x) (p x) (s x)) (P x) d (i x).2
  have hZ : PanelRead E Z := fun l => h.panel (P := P)
    hn hd hq (fun _ => rate_pos _) (fun _ => min_le_right _ _) hi.block l
  have test : B E (fun x => stamp (uniform (P x) f (S.k (χ x))) (Z x)
      (v x) (Cost.Integral.weight f) (z x)) :=
    PanelRead.stamp hZ ht hv (UCost.Local.standardRules (P := 1) hf)
      WSlope.Raw.peers hb hz
  apply test.congr
  intro x
  unfold Fast.marks
  refine Iff.trans (stamp_eq f (hf _) (Z x) (v x) (z x)).symm ?_
  exact stamp_irrel _ _ _ _ _

omit [Work S] in
theorem horizon_cost (h d : ℕ) (hn : N E n) : N E (fun x => horizon h (n x) d) :=
  (N.const _).mul ((N.const _).mul ((hn.mul (.const d)).add (.const 1)))

omit [Work S] in
theorem fee_cost (hf : Stable S f) (hn : N E n) :
    N E (fun x => fee (specialize (S.k (χ x)) f) (n x)) := by
  have hg := (N.const (Cost.Integral.weight f)).mul (hn.mul (.const d))
  exact (((N.const (Fintype.card (WSlope.Missing (Known a d)))).mul hg).add
    ((N.const (Fintype.card (Address f))).mul hg)).congr fun _ => (fee_eq _ (hf _)).symm

omit [Work S] in
theorem bill_cost (hf : Stable S f) (hn : N E n) (hm : N E M) :
    N E (fun x => bill (specialize (S.k (χ x)) f) (n x) (M x)) :=
  ((hm.mul hm).mul (hn.pow a)).mul (fee_cost hf hn)

omit [Work S] in
theorem side_cost (hf : Stable S f) (hn : N E n) (hm : N E M) :
    N E (fun x => side (specialize (S.k (χ x)) f) (n x) (M x)) :=
  ((bill_cost hf hn hm).add ((hn.mul (.const d)).max (fee_cost hf hn))).add (.const 1)

end UFast

end

noncomputable section
namespace UFast
open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical
variable {S : Spec} [Work S] {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}

open WSlope.Global Fast
variable {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
  {s : (x : X) → State (n x) (S.k (χ x))} {q P M : X → ℕ}
  {a d : ℕ} {e : (x : X) → Block a (Fin (n x))}
  {r : (x : X) → Pair (M x)}
open Cost.Integral
variable {ℓ : ℕ} {f : Cost.Integral.Family a d ℓ}
  {v : (x : X) → Fin (m x) → Row (n x) (S.k (χ x))}
  {z : (x : X) → Row (n x) (S.k (χ x))}
  {i : (x : X) → Jobs a (n x) (M x)}

open WScaling.Change.Search

theorem Bundle.checks (h : Bundle E g p s) (hn : N E n) (hm : N E M)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hf : Stable S f) (hv : ListAccess E v)
    (hc : ∀ x, Cover (specialize (S.k (χ x)) f) (g x) (p x) (s x) (M x) (v x)) :
    Checks E (fun x => Fast.marks (M := M x) (specialize (S.k (χ x)) f) (g x) (p x) (s x) (v x))
      (fun x => fee (specialize (S.k (χ x)) f) (n x)) (fun x => side (specialize (S.k (χ x)) f) (n x) (M x)) := by
  refine ⟨side_cost hf hn hm,fun x => (hc x).controlled (hd x),?_,?_⟩
  · intro x
    exact Nat.lt_succ_of_le ((jobs_bill _ _ _).trans (Nat.le_add_right _ _))
  intro Y σ D e u v' w hu hv' hw
  unfold Pass
  apply all_jobs (hn.comp e) (hm.comp e)
  intro Z τ U b i hi
  let l := e.trans b
  have test (t : (y : Y) → Row (n (σ y)) (S.k (χ (σ y)))) (ht : UCost.RCost.Center D t) :
      B U (fun y => Fast.marks (specialize (S.k (χ (σ (τ y)))) f) (g (σ (τ y))) (p (σ (τ y))) (s (σ (τ y)))
        (v (σ (τ y))) (i y) (t (τ y))) :=
    (h.comp l).marks (z := fun y => t (τ y)) (hn.comp l) (fun _ => hd _)
      hf (hv.comp l) hi (fun l' => ht (b.trans l'))
  exact ((test u hu).or (test v' hv')).imp (test w hw)

theorem Bundle.construct (h : Bundle E g p s) (hn : N E n) (hm : N E M)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hf : Stable S f) (hv : ListAccess E v)
    (hc : ∀ x, Cover (specialize (S.k (χ x)) f) (g x) (p x) (s x) (M x) (v x)) :
    Emits E (fun x => Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (g x) (p x) (s x) (M x)) := by
  obtain ⟨θ,hθ,hg⟩ := (h.checks hn hm hd hf hv hc).consolidate hn hv
    (fun x => (hc x).found (hd x))
  exact ⟨θ,hθ,fun x => ⟨(hc x).reserve (hd x) (hg x).1,(hg x).2⟩⟩

theorem Bundle.guard (h : Bundle E g p s) (hn : N E n) (hm : N E M)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hf : Stable S f) (hz : UCost.RCost.Center E z)
    (hp : ∀ x, 0 < (s x).prec.toNat)
    (hr : ∀ x, Reserve (specialize (S.k (χ x)) f) (g x) (p x) (s x) (z x) (M x)) :
    ∃ G : (x : X) → Guard (n x) (S.k (χ x)), UCost.RCost.Center E (fun x => (G x).start) ∧
      UValueSearch.GuardTest E G ∧
      (∀ x, (∑ i, (G x).cost i) ≤ bill (specialize (S.k (χ x)) f) (n x) (M x)) ∧
      ∀ x y, (∀ i, MvPolynomial.eval y ((G x).f i) ≠ 0) →
        Reserve (specialize (S.k (χ x)) f) (g x) (p x) (s x) y (M x) := by
  choose G hg hb he using (fun x => (hr x).guard (hp x) (hd x))
  have hv : ListAccess E (fun x => solo (z x)) :=
    by
      refine ⟨.const 1,?_⟩
      intro Y σ D e j hj Z τ U l
      exact hz (e.trans l)
  refine ⟨G,?_,?_,hb,fun x y hy => ((hr x).cover (hp x)).reserve (hd x) ((he x y).mp hy)⟩
  · simp only [hg]
    exact hz
  intro Y σ D e y hy
  simp only [he]
  apply all_jobs (hn.comp e) (hm.comp e)
  intro U τ V b i hi
  let l := e.trans b
  exact (h.comp l).marks (z := fun t => y (τ t)) (hn.comp l) (fun _ => hd _)
    hf (hv.comp l) hi (fun t => hy (b.trans t))

end UFast

end
