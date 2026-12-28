import WeightedEdmonds.Local.Coverage
import WeightedEdmonds.Search.Panels
import WeightedEdmonds.Search.Trials

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open Cost
variable {k ι : Type} [Field k] [Fintype ι] {n a d M j : ℕ} {g : Poly n k} {p : Weight n}
    {s : State n k} {θ : Fin n → k} {f : ι → WSlope.Test (Local a d) k}

variable {K : Type} [Field K] {H : K → ℕ} [Work H k]

abbrev Jobs (a n M : ℕ) := Pair M × Block a (Fin n)

def fee (f : ι → WSlope.Test (Local a d) k) (n : ℕ) :=
  WSlope.Param.blockCost n (WSlope.Raw.boxTests f)

def bill (f : ι → WSlope.Test (Local a d) k) (n M : ℕ) :=
  M*M*n^a * fee f n

def side (f : ι → WSlope.Test (Local a d) k) (n M : ℕ) :=
  bill f n M + max (n*d) (fee f n) + 1

def horizon (h n d : ℕ) := (2*h.factorial)*(2*seed n d)

def Cover (f : ι → WSlope.Test (Local a d) k) (g : Poly n k)
    (p : Weight n) (s : State n k) (M : ℕ) {m : ℕ}
    (v : Fin m → Fin n → k) : Prop :=
  ∀ i : Jobs a n M, ∃ j ord,
    CertifiedAt (canonical (span s.prec.toNat i.1) f)
      (stateAt g (weights (rate i.1) p) (stretch (rate i.1) g p s)
        (span s.prec.toNat i.1) d (v j)) i.2 ord

theorem Reserve.pairs (hr : Reserve f g p s θ M) (hp : 0 < s.prec.toNat) (i : Pair M) :
    regular f g p s θ (rate i) (span s.prec.toNat i) :=
  hr _ (rate_pos _) _ (span_pos hp _) ((min_le_left _ _).trans i.2.isLt) (min_le_right _ _)

def solo (θ : Fin n → k) : Fin 1 → Fin n → k := fun _ => θ

theorem Reserve.cover (hr : Reserve f g p s θ M) (hp : 0 < s.prec.toNat) :
    Cover f g p s M (solo θ) := by
  intro i
  exact ⟨0,(hr.pairs hp i.1).2 i.2⟩

theorem side_large (f : ι → WSlope.Test (Local a d) k) (n M j : ℕ) :
    taskCost (canonical j f) n < side f n M :=
  Nat.lt_succ_of_le (Nat.le_add_left _ _)

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WSlope WSlope.LocalEval
open Cost
open scoped Classical
variable {k A : Type} [Field k] [Fintype A]
    {n a d P m ℓ : ℕ} {g : Poly n k} {p : Weight n} {s : State n k} {θ : Fin n → k}
    {sys : System a d A k} {e : Block a (Fin n)} {ord : A → ℕ}
    {v : Fin m → Fin n → k}

abbrev Panel (n P a d : ℕ) (k : Type) [Field k] :=
  (Fin n → k) → Slice P (Local a d) k

def panel (g : Poly n k) (p : Weight n) (s : State n k) (P d : ℕ) (e : Block a (Fin n)) :
    Panel n P a d k :=
  fun y => centerPart e (WSlope.Global.observe a (stateAt g p s P d y))

variable {Z : Panel n P a d k}

def orderAt (sys : System a d A k) (Z : Panel n P a d k) (v : Fin m → Fin n → k)
    (i : A) : ℕ :=
  first (sys.bound+1) fun b => ∃ j, ∃ r ∈ sys.peers i,
    Polynomial.coeff (atCenter (Z (v j)) (sys.tests r)) b.val ≠ 0

omit [Fintype A] in
theorem orderAt_eq (hd : ∀ i, degreeOf i g ≤ d) (hb : Limit sys P) (j : Fin m)
    (h : CertifiedAt sys (stateAt g p s P d (v j)) e ord) :
    orderAt sys (panel g p s P d e) v = ord := by
  funext i
  have hu := WSlope.Param.Init.order_limit h hb i
  let Z := panel g p s P d e
  let hit (b : Fin (sys.bound+1)) := ∃ t, ∃ r ∈ sys.peers i,
    Polynomial.coeff (atCenter (Z (v t)) (sys.tests r)) b.val ≠ 0
  have hl : first (sys.bound+1) hit ≤ ord i := by
    apply first_min (p := hit) ⟨ord i, Nat.lt_succ_of_le hu⟩
    obtain ⟨r,hr,hn⟩ := h.attained i
    refine ⟨j,r,hr,?_⟩
    change Polynomial.coeff _ (ord i) ≠ 0
    rw [← h.common i r hr]
    exact hn
  apply Nat.le_antisymm hl
  by_contra! he
  obtain ⟨t,r,hr,hn⟩ := first_ok (p := hit) (hl.trans_lt (Nat.lt_succ_of_le hu))
  apply hn
  apply lower_origin (lower_transfer hd h.lower (v t)) r
  rw [h.common i r hr]
  exact he

abbrev Token (a d : ℕ) (A : Type) (ℓ : ℕ) :=
  WSlope.LocalEval.Choice (Known a d) A ℓ × (A → A × WSlope.Exponents (Local a d) ℓ)

def accepts (sys : System a d A k) (Z : Panel n P a d k) (ord : A → ℕ)
    (w : Token a d A ℓ) (y : Fin n → k) :=
  (jac (Z y) sys.tests ord w.1).det ≠ 0 ∧
    ∀ i, (w.2 i).1 ∈ sys.peers i ∧
      center (Z y) (sys.tests (w.2 i).1) (ord (w.2 i).1)
        (WSlope.box _ ℓ (w.2 i).2) ≠ 0

variable [DecidableEq A]

theorem has_token (hr : ∀ i, ∀ m ∈ (sys.tests i).support, WSlope.mass m ≤ ℓ)
    (h : CertifiedAt sys (stateAt g p s P d θ) e ord) :
    ∃ w : Token a d A ℓ, accepts sys (panel g p s P d e) ord w θ := by
  obtain ⟨q,hq⟩ := (passes_iff hr).mpr h.good
  have hp (i : A) : ∃ r : A × WSlope.Exponents (Local a d) ℓ,
      r.1 ∈ sys.peers i ∧ center (panel g p s P d e θ) (sys.tests r.1) (ord r.1)
        (WSlope.box _ ℓ r.2) ≠ 0 := by
    obtain ⟨b,hb,ht⟩ := h.attained i
    obtain ⟨z,hz⟩ := (center_nonzero (hr b) (ord b)).mp ht
    exact ⟨(b,z),hb,hz⟩
  choose r hr using hp
  exact ⟨(q,r),hq,hr⟩

theorem accepts.cert (hd : ∀ i, degreeOf i g ≤ d)
    (hr : ∀ i, ∀ m ∈ (sys.tests i).support, WSlope.mass m ≤ ℓ)
    (h : CertifiedAt sys (stateAt g p s P d θ) e ord)
    {w : Token a d A ℓ} {y : Fin n → k} (ht : accepts sys (panel g p s P d e) ord w y) :
    CertifiedAt sys (stateAt g p s P d y) e ord := by
  refine ⟨lower_transfer hd h.lower y,h.common,?_,(passes_iff hr).mp ⟨w.1,ht.1⟩⟩
  intro i
  exact ⟨(w.2 i).1,(ht.2 i).1,(center_nonzero (hr _) _).mpr ⟨_,(ht.2 i).2⟩⟩

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open Cost
variable {k ι : Type} [Field k] [Fintype ι] {n a d M q j : ℕ}
    {g : Poly n k} {p : Weight n} {s : State n k} {θ : Fin n → k}
    {f : ι → WSlope.Test (Local a d) k}

variable {K : Type} [Field K] {H : K → ℕ} [Work H k] [DecidableEq k]
    {w : (b : ℕ) → Block b (Fin n) → Set (Fin n)} {ε : ℤ} {t : ℕ}
    (hfamilies : ∀ q (hq : 0 < q), (clock (Time.model k) q hq).Family g p s d a (pins w θ))
    (hs : Valid (terms g) p s) (hd : ∀ i, degreeOf i g ≤ d)
    (m : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1) (hp : (d:ℤ) < s.prec)
    (h1 : 1 ≤ d) (hl : Light d w) (hb : BalancedPins (Time.model k) g p s d a w θ)
    (hex : Existence f g)

include hfamilies hs hd hε hp hl hex in
theorem reach :
    Cover f g (change p m ε) (step d m ε s) M
      (cloud H (width a d) (side f n M) θ) := by
  intro i
  have hv := valid (rate i.1) (step_valid m hs (terms_bounded hd) hε hp)
  obtain ⟨y,hy⟩ := hex hv (span (step d m ε s).prec.toNat i.1)
  obtain ⟨ord,ho⟩ := hy.2 i.2
  obtain ⟨z,hz,hcert⟩ := grid_block (Time.model k) (rate_pos i.1)
    (hfamilies _ (rate_pos i.1)) hs hd m hε (min_le_right _ _) i.2 ord ho
    (pool H k (side f n M)) (by rw [pool_card]; exact side_large f _ _ _)
  obtain ⟨v,hv⟩ := cloud_options hl θ (Nat.succ_pos _) hz
  exact ⟨v,ord,hv.symm ▸ hcert⟩

include hs hd hε hp h1 hl hb hex in
theorem reach_digit :
    Cover f g (change p m ε) (step d m ε s) M
      (cloud H (width a d) (side f n M) θ) :=
  reach (fun _ _ => all_clocks _ hs hd hp h1 hb) hs hd m hε hp hl hex

include hs hd m h1 hl hb hex in
theorem reach_cut (hle : WScaling.budget n d ≤ s.prec) :
    Cover f g p (applyOp d s .cut) M
      (cloud H (width a d) (side f n M) θ) := by
  have hv := trim_valid hs hle
  have hh := reach (H := H) (M := M) (fun q hq =>
    (all_clocks (clock (Time.model k) q hq) hs hd ((margin_seed m d).trans_le hle) h1 hb).trimmed
      hs hd (margin_seed m d) hle) hv hd m (ε := 0) (by decide) (margin_seed m d) hl hex
  rw [noChange,noStep hv hd (margin_seed m d) m] at hh
  exact hh

include hs hd hε hp h1 hl hb in
theorem reach_probe (ht : n*d < t) :
    ∃ j, MvPolynomial.eval (cloud H (width a d) t θ j)
      (WScaling.Polynomial.normalized (change p m ε) (step d m ε s).mu g 0) ≠ 0 := by
  have hz := ((all_clocks (Time.model k) hs hd hp h1 hb) 1 (Nat.succ_le_succ (Nat.zero_le _))
    (singletonBlock m)).leading_budget hs hd (pin_degree _ _) (0 : Fin 1) hε
  obtain ⟨z,hz,ho⟩ := budget_hit _ hz (pool H k t) (by rw [pool_card]; exact ht)
  obtain ⟨j,hj⟩ := cloud_options (a := a) (j := none) (m := m) hl θ (Nat.zero_le _ |>.trans_lt ht)
    (pinList_has hz)
  exact ⟨j,by rw [hj]; exact ho⟩

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WSlope WSlope.LocalEval
open Cost
open scoped Classical
variable {k A : Type} [Field k] [Fintype A] {n a d P m ℓ : ℕ} {g : Poly n k} {p : Weight n}
    {s : State n k} {sys : System a d A k} {e : Block a (Fin n)} {ord : A → ℕ} {v : Fin m → Fin n → k}
variable {Z : Panel n P a d k}

def least {I : Type} [Fintype I] (P : I → Prop) (w : I) : Prop :=
  P w ∧ ∀ u, P u → (Fintype.equivFin I w).val ≤ (Fintype.equivFin I u).val

theorem least.unique {I : Type} [Fintype I] {P : I → Prop} {w u : I}
    (h : least P w) (h' : least P u) : w = u :=
  (Fintype.equivFin I).injective (Fin.ext (Nat.le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)))

theorem exists_least {I : Type} [Fintype I] {P : I → Prop} (h : ∃ i, P i) :
    ∃ i, least P i := by
  let D := Finset.univ.filter P
  have hne : D.Nonempty := by obtain ⟨i,hi⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image D (fun u => (Fintype.equivFin I u).val) hne
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun u hu => hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)⟩

variable [DecidableEq A]

def stamp (sys : System a d A k) (Z : Panel n P a d k) (v : Fin m → Fin n → k)
    (ℓ : ℕ) (y : Fin n → k) : Prop :=
  ∃ w : Token a d A ℓ,
    least (fun w => ∃ j, accepts sys Z (orderAt sys Z v) w (v j)) w ∧
    accepts sys Z (orderAt sys Z v) w y

theorem fixed_token (hd : ∀ i, degreeOf i g ≤ d) (hb : Limit sys P)
    (hr : ∀ i, ∀ m ∈ (sys.tests i).support, WSlope.mass m ≤ ℓ)
    (j : Fin m) (h : CertifiedAt sys (stateAt g p s P d (v j)) e ord) :
    ∃ (w : Token a d A ℓ) (b : Fin m), accepts sys (panel g p s P d e) ord w (v b) ∧
      ∀ y, stamp sys (panel g p s P d e) v ℓ y ↔ accepts sys (panel g p s P d e) ord w y := by
  let T := fun w : Token a d A ℓ => ∃ i, accepts sys (panel g p s P d e) ord w (v i)
  obtain ⟨w₀,hw₀⟩ := has_token hr h
  obtain ⟨w,hw⟩ := exists_least (P := T) ⟨w₀,j,hw₀⟩
  obtain ⟨b,hb'⟩ := hw.1
  refine ⟨w,b,hb',?_⟩
  intro y
  rw [stamp,orderAt_eq hd hb j h]
  constructor
  · rintro ⟨u,hu,ht⟩
    have he := least.unique (P := T) hu hw
    rw [he] at ht
    exact ht
  · exact fun hy => ⟨w,hw,hy⟩

theorem stamp.cert (hd : ∀ i, degreeOf i g ≤ d) (hb : Limit sys P)
    (hr : ∀ i, ∀ m ∈ (sys.tests i).support, WSlope.mass m ≤ ℓ)
    (j : Fin m) (h : CertifiedAt sys (stateAt g p s P d (v j)) e ord)
    {y : Fin n → k} (ht : stamp sys (panel g p s P d e) v ℓ y) :
    CertifiedAt sys (stateAt g p s P d y) e ord := by
  obtain ⟨w,_,_,he⟩ := fixed_token hd hb hr j h
  exact accepts.cert hd hr h ((he y).mp ht)

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WSlope WSlope.LocalEval
open Cost
open scoped Classical
variable {k A : Type} [Field k] [Fintype A] {n a d P ℓ : ℕ} {g : Poly n k} {p : Weight n}
    {s : State n k} {θ : Fin n → k} {sys : System a d A k} {e : Block a (Fin n)} {ord : A → ℕ}

open WSlope.Param

theorem principal (hd : ∀ i, degreeOf i g ≤ d)
    {w : Token a d A ℓ} (h : accepts sys (panel g p s P d e) ord w θ) :
    ∃ U : Poly n k, U.totalDegree ≤ blockCost n sys.tests ∧
      ∀ y, MvPolynomial.eval y U ≠ 0 ↔ accepts sys (panel g p s P d e) ord w y := by
  let L := lead (stateAt g p s P d 0) e sys.tests ord
  let R := systemMatrix (Known a d) (mi w.1) (me w.1) L
  let r (i : A) := coeff (WSlope.box _ ℓ (w.2 i).2) (L (w.2 i).1)
  refine ⟨R.det * ∏ i, r i,?_,?_⟩
  · let D := testDegree sys.tests * (n*d)
    have hb (i) : WSlope.Param.Bounded (L i) D := by
      simpa only [Fintype.card_fin] using
        lead_degree (stateAt g p s P d 0) e sys.tests ord i
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply det_degree
      intro i j
      change (coeff (me w.1 i) (tangent (L (mi w.1 i)) (unitVec _ j.val))).totalDegree ≤ D
      rw [tangent_unit]
      exact (hb _).diff _ _
    · apply (totalDegree_finset_prod _ r).trans
      have he := Finset.sum_le_sum (s := Finset.univ)
        (f := fun i => (r i).totalDegree) (g := fun _ => D)
        (fun i _ => hb (w.2 i).1 (WSlope.box _ ℓ (w.2 i).2))
      simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using he
  · intro y
    have he : mapTests (MvPolynomial.eval y) L =
        knownReduced (panel g p s P d e y) sys.tests ord := by
      unfold L
      rw [lead_eval,stateAt,moved_coefficients _ _ _ (current_degree hd _ _ _),add_zero]
      rfl
    unfold R
    rw [map_mul,map_prod,RingHom.map_det,map_systemMatrix,he,mul_ne_zero_iff,
      Finset.prod_ne_zero_iff,accepts,jac_eq]
    apply and_congr_right
    intro _
    have hh (i : A) : MvPolynomial.eval y (r i) =
        center (panel g p s P d e y) (sys.tests (w.2 i).1) (ord (w.2 i).1)
          (WSlope.box _ ℓ (w.2 i).2) := by
      rw [center_eq]
      unfold r
      rw [← coeff_map]
      exact congrArg (coeff _) (congrFun he (w.2 i).1)
    simp only [hh,Finset.mem_univ,forall_true_left]
    exact ⟨fun ht i => ⟨(h.2 i).1,ht i⟩,fun ht i => (ht i).2⟩

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

open WSlope.Global
variable {g : (x : X) → Poly (n x) k} {p : (x : X) → Weight (n x)} {q P : X → ℕ}

section
variable {n q P J : ℕ}

def shrinkIndex (hq : 0 < q) (h : J ≤ q*P) (i : Fin J) : Fin P :=
  ⟨i.val / q,(Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_le ((Nat.mul_comm q P) ▸ h))⟩

theorem resample_eq (g : Poly n k) (p : Weight n) (μ : ℤ)
    (hq : 0 < q) (h : J ≤ q*P) (i : Fin J) (hi : i.val % q = 0) :
    current g (weights q p) ((q : ℤ)*μ) J i = current g p μ P (shrinkIndex hq h i) :=
  (current_stretched g p μ P hq).exact _ ⟨i.val,i.isLt.trans_le h⟩
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hi)).symm

theorem resample_zero (g : Poly n k) (p : Weight n) (μ : ℤ)
    (hq : 0 < q) (h : J ≤ q*P) (i : Fin J) (hi : i.val % q ≠ 0) :
    current g (weights q p) ((q : ℤ)*μ) J i = 0 :=
  (current_stretched g p μ P hq).rest ⟨i.val,i.isLt.trans_le h⟩ (hi ∘ Nat.mod_eq_zero_of_dvd)
end

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open scoped Classical
variable {k ι : Type} [Field k] [Fintype ι] {n a d M j : ℕ} {g : Poly n k} {p : Weight n}
    {s : State n k} {θ : Fin n → k} {f : ι → WSlope.Test (Local a d) k}

variable {m : ℕ} {v : Fin m → Fin n → k}

def effort (f : ι → WSlope.Test (Local a d) k) :=
  testDegree (WSlope.Raw.boxTests f)

def marks (f : ι → WSlope.Test (Local a d) k) (g : Poly n k)
    (p : Weight n) (s : State n k) (v : Fin m → Fin n → k) (i : Jobs a n M) :=
  stamp (canonical (span s.prec.toNat i.1) f)
    (panel g (weights (rate i.1) p) (stretch (rate i.1) g p s)
      (span s.prec.toNat i.1) d i.2) v (effort f)

theorem Cover.marked (hc : Cover f g p s M v) (hd : ∀ i, degreeOf i g ≤ d)
    (i : Jobs a n M) :
    ∃ U : Poly n k, U.totalDegree ≤ fee f n ∧
      (∀ y, MvPolynomial.eval y U ≠ 0 ↔ marks f g p s v i y) ∧
      ∃ j, marks f g p s v i (v j) := by
  obtain ⟨j,ord,h⟩ := hc i
  obtain ⟨w,b,hb,ht⟩ := fixed_token hd (limit _ f) (testDegree_bound _) j h
  obtain ⟨U,hu,he⟩ := principal hd hb
  exact ⟨U,hu,fun y => (he y).trans (ht y).symm,b,(ht _).mpr hb⟩

theorem Cover.controlled (hc : Cover f g p s M v) (hd : ∀ i, degreeOf i g ≤ d)
    (i : Jobs a n M) :
    Controlled (marks f g p s v i) (fee f n) := by
  obtain ⟨U,hu,he,_⟩ := hc.marked hd i
  exact fun y hy => ⟨U,(he y).mpr hy,hu,fun z => (he z).mp⟩

theorem Cover.found (hc : Cover f g p s M v) (hd : ∀ i, degreeOf i g ≤ d)
    (i : Jobs a n M) :
    ∃ j, marks f g p s v i (v j) := by
  obtain ⟨_,_,_,hh⟩ := hc.marked hd i
  exact hh

theorem Cover.reserve (hc : Cover f g p s M v) (hd : ∀ i, degreeOf i g ≤ d)
    (h : ∀ i : Jobs a n M, marks f g p s v i θ) :
    Reserve f g p s θ M := by
  apply reserve_of_pairs
  intro i
  refine ⟨limit _ _,?_⟩
  intro e
  obtain ⟨j,ord,hj⟩ := hc (i,e)
  exact ⟨ord,stamp.cert hd (limit _ f) (testDegree_bound _) j hj (h (i,e))⟩

theorem jobs_bill (f : ι → WSlope.Test (Local a d) k) (n M : ℕ) :
    Fintype.card (Jobs a n M) * fee f n ≤ bill f n M := by
  apply Nat.mul_le_mul_right
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_fin] using WSlope.Param.card_blocks (s := a) (μ := Fin n)

theorem Reserve.guard (hr : Reserve f g p s θ M) (hp : 0 < s.prec.toNat)
    (hd : ∀ i, degreeOf i g ≤ d) :
    ∃ G : WScaling.Change.Search.Guard n k,
      G.start = θ ∧ (∑ i, G.cost i) ≤ bill f n M ∧
      ∀ y, (∀ i, MvPolynomial.eval y (G.f i) ≠ 0) ↔ ∀ i : Jobs a n M, marks f g p s (solo θ) i y := by
  choose U hu he hh using fun i => (hr.cover hp).marked hd i
  have hold (i) : MvPolynomial.eval θ (U i) ≠ 0 := by
    obtain ⟨j,hj⟩ := hh i
    exact (he i _).mpr hj
  refine ⟨⟨Jobs a n M,U,fun _ => fee f n,hu,θ,hold⟩,rfl,?_,fun y => forall_congr' (fun i => he i y)⟩
  change (∑ _ : Jobs a n M, fee f n) ≤ bill f n M
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using jobs_bill f n M

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

open WSlope.Global
variable {g : (x : X) → Poly (n x) k} {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) k}
    {M : X → ℕ} {a d : ℕ}

open scoped Classical
variable {ι : Type} [Fintype ι] {f : ι → WSlope.Test (Local a d) k} {z : (x : X) → Row (n x) k}

open WScaling.Change.Search

def Firm (H : K → ℕ) [Work H k] (f : ι → WSlope.Test (Local a d) k)
    {n : ℕ} (g : Poly n k) (p : Weight n) (s : State n k) (M : ℕ) (z : Row n k) : Prop :=
  Reserve f g p s z M ∧ ∀ j, hgt H (z j) ≤ side f n M + 2

end Fast

end
