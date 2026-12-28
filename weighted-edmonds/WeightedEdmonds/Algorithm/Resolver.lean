import WeightedEdmonds.Algorithm.Width
import WeightedEdmonds.Search.Bound
import WeightedEdmonds.Search.Choose
import WeightedEdmonds.Search.Testing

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

theorem count_rows {k : Type} [Field k] (h : active k f) :
    Nat.card (WScaling.Change.Rows (specialize k f)) = Nat.card (Address f) := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact card_address f h

omit [Work S] in
theorem grid_cost (hf : Stable S f) (floor : ℕ) (hn : N E n) (hp : N E P) :
    N E (fun x => gridSize (specialize (S.k (χ x)) f) floor (n x) (P x)) := by
  have h₀ := horizon_cost (height a d floor) d hn
  have h₁ := bill_cost hf hn h₀
  have h₂ : N E (fun x => places (n x) (Weighted.Capacity.limit a d floor)) :=
    (N.const _).mul ((hn.add (.const 1)).pow _)
  have h₃ : N E (fun x => firstPay (specialize (S.k (χ x)) f) floor (n x)) :=
    ((h₂.mul (.const _)).add (.const _)).add h₁
  apply ( (h₃.add (UValueSearch.Pencil.fee_cost a d floor (Nat.card (Address f)) hn hp)).add
    (.const 1)).congr
  intro x
  rw [gridSize,count_rows (hf _)]

theorem pay {k : Type} [Field k] {n : ℕ} (h : active k f)
    (h1 : 1 ≤ d) (G : Guard n k)
    (hb : (∑ i, G.cost i) ≤ bill (specialize k f) n (reserveSize a d floor n)) (P : ℕ) :
    (blueprint (Time.Q k) n a d floor h1).firstCost G +
      ValueSearch.Pencil.fee n P a d floor (Nat.card (Address f)) <
      gridSize (specialize k f) floor n P := by
  rw [← count_rows h]
  exact paid h1 G hb P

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

theorem select (h1 : 1 ≤ d) (ha : 0 < a)
    (hf : ∀ i, WSlope.Param.LowDegree (specialize (S.k i) f) floor)
    (hL : Stable S f) (hn : N E n)
    (hr : ∀ x i, (A x i).rank ≤ d)
    (hv : ∀ x, Valid (terms (pencil (C x) (A x)).det) (p x) (s x))
    (hd : ∀ x i, MvPolynomial.degreeOf i (pencil (C x) (A x)).det ≤ d)
    (h : Bundle E (fun x => (pencil (C x) (A x)).det) p s)
    (hp : ∀ x, (d:ℤ) < (s x).prec) (hs : ∀ x, (s x).prec.toNat ≤ 2*seed (n x) d)
    (hz : UCost.RCost.Center E z)
    (hg : ∀ x, Reserve (specialize (S.k (χ x)) f) (pencil (C x) (A x)).det
      (p x) (s x) (z x) (reserveSize a d floor (n x))) :
    Emits E (fun x => TestPoint a d (pencil (C x) (A x)).det (p x) (s x)) := by
  letI : ∀ i, Infinite (S.k i) :=
    fun i => Infinite.of_injective (grid (S.H i)) (grid_inj (S.H i) (S.k i))
  letI : ∀ i, Infinite (Time.Q (S.k i)) := fun i =>
    Infinite.of_injective (Time.model (S.k i)).base (Time.model (S.k i)).base.injective
  let b := fun x => book (specialize (S.k (χ x)) f) (pencil (C x) (A x)).det (p x) (s x) (z x)
  have hpos : ∀ x, 0 < (s x).prec.toNat := fun x => by have := hp x; omega
  have hm : N E (fun x => reserveSize a d floor (n x)) := horizon_cost _ _ hn
  obtain ⟨G,hstart,test,hbill,hpass⟩ := h.guard (z := z) hn hm hd hL hz hpos hg
  let t := fun x => gridSize (specialize (S.k (χ x)) f) floor (n x) (s x).prec.toNat
  have hcost := grid_cost hL floor hn h.prec
  have hc := fun x => pay (floor := floor) (hL _) h1 (G x) (hbill x) (s x).prec.toNat
  have hy (x) : (blueprint (Time.Q (S.k (χ x))) (n x) a d floor h1).firstCost (G x) <
      (ValueSearch.gridSet (S.H (χ x)) (t x) : Finset (S.k (χ x))).card := by
    rw [ValueSearch.grid_card]
    exact (Nat.le_add_right _ _).trans_lt (hc x)
  have he := fun x => (hg x).evaluates (hd x) (hpos x) (hs x)
  have prep := fun x => Fast.ready h1 (hf _) (hv x) (hd x) (hpos x) (hs x) (G x) (hpass x) (hy x)
  obtain ⟨top,htop,hbound⟩ := UCost.Local.center_bound hn.small (c := fun x => (G x).start) hstart
  obtain ⟨y,R,hy',_,hresult,_⟩ := UValueSearch.Pencil.choose (S := S)
    (L := fun i => Time.Q (S.k i)) (Γ := fun _ => Time.Group)
    (u := fun i => Time.valuation (S.k i)) (res := fun i => Time.data (S.k i))
    (T := fun i => Time.t (S.k i)) (fun i => Time.model (S.k i))
    (f := fun x => specialize (S.k (χ x)) f) (M := C) (A := A) (store := b) (p := p) (v := s)
    (g := t) (guard := G) (floor := floor) (size := Nat.card (Address f))
    (fun _ => rfl) ha h1 hr hv hd hpos he hy hc (fun x => by rw [← count_rows (hL (χ x))]; exact prep x) hn h.prec hcost
    (fun e => h.eval e) test hstart htop hbound
  refine ⟨y,hy',?_⟩
  intro x
  exact ⟨_,(hresult x).1,(hresult x).2 _ _ _ ((hg x).explains (hd x) (hv x) (hp x) (hs x))⟩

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

def Made (E : Env S χ) (f : Cost.Integral.Family a d ℓ)
    (g : (x : X) → Poly (n x) (S.k (χ x))) (p : (x : X) → Weight (n x))
    (s : (x : X) → State (n x) (S.k (χ x))) (M : X → ℕ) : Prop :=
  ∃ θ : (x : X) → Row (n x) (S.k (χ x)),
    UCost.P E (fun x => _root_.RCost.pack (enc (S.H (χ x))) (_root_.RCost.view a d (g x) (p x) (s x) (θ x))) ∧
    ∀ x, Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (g x) (p x) (s x) (M x) (θ x)

theorem Bundle.made (h : Bundle E g p s) (hn : N E n)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (he : Emits E (fun x => Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (g x) (p x) (s x) (M x))) :
    Made E f g p s M := by
  obtain ⟨θ,hθ,hF⟩ := he
  refine ⟨θ,?_,hF⟩
  apply UCost.RCost.pack_cost (b := fun x => _root_.RCost.view a d (g x) (p x) (s x) (θ x))
    hn h.mu h.prec hθ
  exact Oracle.sparse (c := θ)
    (q := fun x => current (g x) (p x) (s x).mu (s x).prec.toNat)
    h.eval hn (fun x => current_degree (hd x) _ _ _) hθ a

variable (h : Bundle E g p s) (hn : N E n) (hm : N E M)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (hs : ∀ x, Valid (terms (g x)) (p x) (s x))
    (h1 : 1 ≤ d) (hf : Stable S f) (hex : ∀ x, Existence (specialize (S.k (χ x)) f) (g x))
    (test : Emits E (fun x => TestPoint a d (g x) (p x) (s x)))

include h hn hm hd hs h1 hf hex test in
theorem make_digit (j : (x : X) → Fin (n x)) (ε : X → ℤ)
    (hj : N E (fun x => (j x).val)) (he : I E ε)
    (hl : ∀ x, Legal d (s x) (.digit (j x) (ε x))) :
    Made E f g (fun x => change (p x) (j x) (ε x))
      (fun x => step d (j x) (ε x) (s x)) M := by
  obtain ⟨θ,hθ,hb⟩ := test
  let v := fun x => cloud (S.H (χ x)) (width a d) (side (specialize (S.k (χ x)) f) (n x) (M x)) (θ x)
  have hv : ListAccess E v := cloud_read (a := θ) hn (side_cost hf hn hm) hθ
  have hit (x) : ∃ i, MvPolynomial.eval (v x i)
      (WScaling.Polynomial.normalized (change (p x) (j x) (ε x))
        (step d (j x) (ε x) (s x)).mu (g x) 0) ≠ 0 := by
    obtain ⟨w,hw,hp⟩ := hb x
    exact reach_probe (hs x) (hd x) (j x) ⟨(hl x).1,(hl x).2.1⟩
      (hl x).2.2.1 h1 hw hp (size_lead (specialize (S.k (χ x)) f) _ _)
  have hh := digit_bundle hn hd hs h j ε hj he hl v hv.size hv.get hit
  apply hh.made hn hd
  apply hh.construct hn hm hd hf hv
  intro x
  obtain ⟨w,hw,hp⟩ := hb x
  exact reach_digit (hs x) (hd x) (j x) ⟨(hl x).1,(hl x).2.1⟩
    (hl x).2.2.1 h1 hw hp (hex x)

include h hn hm hd hs h1 hf hex test in
theorem make_cut (j : (x : X) → Fin (n x)) (hl : ∀ x, Legal d (s x) .cut) :
    Made E f g p (fun x => trim (WScaling.budget (n x) d) (s x)) M := by
  obtain ⟨θ,hθ,hb⟩ := test
  have hv := cloud_read (a := θ) (w := width a d) hn (side_cost hf hn hm) hθ
  have hh := cut_bundle hn h hl
  apply hh.made hn hd
  apply hh.construct hn hm hd hf hv
  intro x
  obtain ⟨w,hw,hp⟩ := hb x
  exact reach_cut (hs x) (hd x) (j x) h1 hw hp (hex x) (hl x).1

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

def Loaded (E : Env S χ) (a d : ℕ)
    (g : (x : X) → Poly (n x) (S.k (χ x))) (p : (x : X) → Weight (n x))
    (s : (x : X) → State (n x) (S.k (χ x))) (z : (x : X) → Row (n x) (S.k (χ x))) : Prop :=
  UCost.P E (fun x => _root_.RCost.pack (enc (S.H (χ x))) (_root_.RCost.view a d (g x) (p x) (s x) (z x)))

omit [Work S] in
theorem size_bound (hf : Stable S f) (floor : ℕ) (hn : N E n) :
    Bits E (fun x => side (specialize (S.k (χ x)) f) (n x) (reserveSize a d floor (n x)) + 2) :=
  ((side_cost hf hn (horizon_cost (height a d floor) d hn)).add (.const 2)).small.bits

theorem reload (hn : N E n) (hm : N E m) (hC : Mat E C) (hA : UCost.Local.Coefficients E A)
    (hd : ∀ x i, MvPolynomial.degreeOf i (pencil (C x) (A x)).det ≤ d)
    (hf : Stable S f) (hp : ∀ x, 0 < (s x).prec.toNat)
    (hs : ∀ x, (s x).prec ≤ 2 * WScaling.budget (n x) d)
    (h : Loaded E a d (fun x => (pencil (C x) (A x)).det) p s z)
    (hr : ∀ x, Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (pencil (C x) (A x)).det (p x) (s x)
      (reserveSize a d floor (n x)) (z x)) :
    UCost.RCost.Center E z ∧ Bundle E (fun x => (pencil (C x) (A x)).det) p s := by
  obtain ⟨b,hb,hc,ha⟩ := UCost.Local.matrix_bounds hn.small hm.small hC hA
  obtain ⟨hmu,hp',hz,ht⟩ := UCost.RCost.packed_input (C := C) (A := A) (θ := z) (p := p) (s := s)
    (a := a) hn hm (hb.max (size_bound hf floor hn))
    (fun x i j => (hc x i j).trans (le_max_left _ _))
    (fun x l i j => (ha x l i j).trans (le_max_left _ _))
    (fun x i => ((hr x).2 i).trans (le_max_right _ _)) hs h
  have dev := UCost.Local.standard
    (A := fun x => stateAt (pencil (C x) (A x)).det (p x) (s x)
      (s x).prec.toNat d (z x)) hf hn hp' ht
    (fun x _ => (hr x).1.endpoint (hp x) (horizon_end _ (_root_.RCost.cap_le (hs x))))
  refine ⟨hz,hmu,hp',?_⟩
  exact fun t => UCost.Local.Device.oracle (c := z) (w := p) (μ := fun x => (s x).mu)
    (p := fun x => (s x).prec.toNat) dev hd hm hC hA hz t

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

structure Given (E : Env S χ) (f : Cost.Integral.Family a d ℓ) (floor : ℕ)
    (C : (x : X) → Square (m x) (S.k (χ x))) (A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))) : Prop where
  arity : 0 < a
  width : ∀ x, a < n x
  positive : 1 ≤ d
  labels : N E n
  dimension : N E m
  base : Mat E C
  family : UCost.Local.Coefficients E A
  rank : ∀ x i, (A x i).rank ≤ d
  small : ∀ i, WSlope.Param.LowDegree (specialize (S.k i) f) floor
  laws : Stable S f
  existence : ∀ x, Existence (specialize (S.k (χ x)) f) (pencil (C x) (A x)).det

theorem Given.comp (h : Given E f floor C A) (e : From E σ D) :
    Given D f floor (fun y => C (σ y)) (fun y => A (σ y)) :=
  ⟨h.arity,fun _ => h.width _,h.positive,h.labels.comp e,h.dimension.comp e,
    (fun t => h.base (e.trans t)),fun t => h.family (e.trans t),fun _ => h.rank _,h.small,
    h.laws,fun _ => h.existence _⟩

theorem Given.degree (h : Given E f floor C A) (x : X) (i : Fin (n x)) :
    MvPolynomial.degreeOf i (pencil (C x) (A x)).det ≤ d :=
  (degree_le_rank _ _ _).trans (h.rank x i)

theorem Given.horizon (h : Given E f floor C A) :
    N E (fun x => reserveSize a d floor (n x)) :=
  horizon_cost (height a d floor) d h.labels

variable (h : Given E f floor C A)
    (load : Loaded E a d (fun x => (pencil (C x) (A x)).det) p s z)
    (ok : ∀ x, Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (pencil (C x) (A x)).det (p x) (s x)
      (reserveSize a d floor (n x)) (z x))

include h load ok in
theorem Given.lookup (hv : ∀ x, Valid (terms (pencil (C x) (A x)).det) (p x) (s x)) (hp : ∀ x, (d:ℤ) < (s x).prec)
    (hs : ∀ x, (s x).prec ≤ 2*WScaling.budget (n x) d) :
    Bundle E (fun x => (pencil (C x) (A x)).det) p s ∧
      Emits E (fun x => TestPoint a d (pencil (C x) (A x)).det (p x) (s x)) := by
  obtain ⟨hz,hb⟩ := reload h.labels h.dimension h.base h.family h.degree h.laws
    (fun x => by have := hp x; omega) hs load ok
  exact ⟨hb,select h.positive h.arity h.small h.laws h.labels h.rank (p := p) (s := s)
    (z := z) hv h.degree hb hp (fun x => _root_.RCost.cap_le (hs x)) hz
    (fun x => (ok x).1)⟩

variable (hv : ∀ x, Valid (terms (pencil (C x) (A x)).det) (p x) (s x))

include h load ok hv in
theorem Given.digit (j : (x : X) → Fin (n x)) (ε : X → ℤ)
    (hj : N E (fun x => (j x).val)) (he : I E ε)
    (hl : ∀ x, Legal d (s x) (.digit (j x) (ε x))) :
    Made E f (fun x => (pencil (C x) (A x)).det) (fun x => change (p x) (j x) (ε x))
      (fun x => step d (j x) (ε x) (s x)) (fun x => reserveSize a d floor (n x)) := by
  obtain ⟨hh,ht⟩ := h.lookup load ok hv (fun x => (hl x).2.2.1) (fun x => (hl x).2.2.2.2)
  exact make_digit hh h.labels h.horizon h.degree hv h.positive h.laws h.existence ht j ε hj he hl

include h load ok hv in
theorem Given.cut (hl : ∀ x, Legal d (s x) .cut) :
    Made E f (fun x => (pencil (C x) (A x)).det) p
      (fun x => trim (WScaling.budget (n x) d) (s x)) (fun x => reserveSize a d floor (n x)) := by
  let j := fun x => (⟨a,h.width x⟩ : Fin (n x))
  obtain ⟨hh,ht⟩ := h.lookup load ok hv
    (fun x => (margin_seed (j x) d).trans_le (hl x).1) (fun x => (hl x).2)
  exact make_cut hh h.labels h.horizon h.degree hv h.positive h.laws h.existence ht j hl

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

open WSlope.Param
structure Design (S : Spec) (f : Cost.Integral.Family a d ℓ)
    (floor : ℕ) : Prop where
  arity : 0 < a
  positive : 1 ≤ d
  short : ℓ ≤ 2^a
  sparse : ∀ i, SparseFamily (specialize (S.k i) f) ℓ
  vanishes : ∀ i, Vanishes (model a d (S.k i)) (specialize (S.k i) f)
  small : ∀ i, LowDegree (specialize (S.k i) f) floor
  graded : ∀ i, Graded (specialize (S.k i) f)
  laws : Stable S f

variable (h : Design S f floor) (hn : N E n) (hm : N E m) (hC : Mat E C)
    (hA : UCost.Local.Coefficients E A) (ha : ∀ x i, (A x i).rank ≤ d)
    (hsize : ∀ x, a < n x + m x*m x)

include h hn hm hC hA ha hsize in
theorem Design.given :
    Given E f floor C (fun x => augment (A x)) := by
  letI : ∀ i, Infinite (S.k i) := fun i =>
    Infinite.of_injective (grid (S.H i)) (grid_inj (S.H i) (S.k i))
  have hr (x) (i) : (augment (A x) i).rank ≤ d :=
    (augmented_rank _ (ha x) i).trans (max_le h.positive le_rfl)
  refine ⟨h.arity,hsize,h.positive,hn.add (hm.mul hm),hm,hC,?_,hr,h.small,h.laws,?_⟩
  · exact fun t => UCost.Local.Coefficients.aug (A := A) hA hn hm t
  intro x p s hv P
  obtain ⟨z,hz⟩ := (current_open (C x) (augment (A x)) (hr x) hv
    (h.vanishes _) (h.sparse _) h.short P).exists_point
  exact ⟨z,hz (by rw [Fintype.card_fin]; exact hsize x)⟩

include h hn hm hC hA ha hsize in
theorem Design.start :
    Made E f (fun x => (pencil (C x) (augment (A x))).det) (fun _ _ => 0)
      (fun x => initial (WScaling.budget (n x + m x*m x) d)
        (terms (pencil (C x) (augment (A x))).det))
      (fun x => reserveSize a d floor (n x + m x*m x)) := by
  obtain ⟨θ,hθ,hb⟩ := UCost.Initial.start (g := f) hn hm hC hA h.positive ha h.vanishes h.sparse
    h.short h.graded h.laws hsize
  have G := h.given hn hm hC hA ha hsize
  have L := init_bundle d hn hm hC hA
  have hv : ListAccess E (fun x => solo (θ x)) := by
    refine ⟨.const 1,?_⟩
    intro Y σ D e j hj Z τ U l
    exact hθ (e.trans l)
  apply L.made G.labels G.degree
  apply L.construct G.labels G.horizon G.degree h.laws hv
  intro x
  apply Fast.Reserve.cover
  · exact Fast.Reserve.start (hb x) rfl
  change 0 < (WScaling.budget _ _).toNat
  rw [← seed_eq,Int.toNat_natCast]
  exact Nat.succ_pos _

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

open WScaling.Change.Search Weighted.Capacity
variable {floor : ℕ} {C : (x : X) → Square (m x) (S.k (χ x))}
  {A : (x : X) → Fin (n x) → Square (m x) (S.k (χ x))}

open WSlope.Param
theorem assembled {B b : X → ℕ}
    (h : Design S f floor) (hn : N E n) (hm : N E m) (hC : Mat E C)
    (hA : UCost.Local.Coefficients E A) (ha : ∀ x i, (A x i).rank ≤ d)
    (hsize : ∀ x, a < n x + m x*m x)
    (w : (x : X) → Weight (n x)) (hb : N E b)
    (hw : ∀ x, _root_.RCost.narrow (b x) (w x)) (ha' : UCost.RCost.Access E w)
    (hB : Bits E B) (hc : ∀ x i j, hgt (S.H (χ x)) (C x i j) ≤ B x)
    (hu : ∀ x l i j, hgt (S.H (χ x)) (A x l i j) ≤ B x) :
    ∃ z : X → Option ℤ, UCost.P E (fun x => _root_.RCost.output (S.K (χ x)) (z x)) ∧
      ∀ x, _root_.RCost.Degree (weightedPencil (C x) (A x) (w x)).det (z x) := by
  have G := h.given hn hm hC hA ha hsize
  have hh := size_bound h.laws floor G.labels
  refine UCost.RCost.solve (a := a) h.positive C A ha w hw
    (fun x => Fast.policy (S.H (χ x)) (specialize (S.k (χ x)) f) floor (pencil (C x) (augment (A x))).det)
    hn hm hb ha' (hB.max hh)
    (fun x i j => (hc x i j).trans (le_max_left _ _))
    (fun x l i j => (hu x l i j).trans (le_max_left _ _))
    (fun _ _ _ _ _ hg i => (hg.2 i).trans (le_max_right _ _)) ?_ ?_ ?_
  · exact h.start hn hm hC hA ha hsize
  · intro Y σ D e r p s z i ε _ _ hi he hp hv hg hl
    exact (G.comp e).digit (p := p) (s := s) (z := z) hp hg hv i ε hi he hl
  · intro Y σ D e r p s z _ _ hp hv hg hl
    exact (G.comp e).cut (p := p) (s := s) (z := z) hp hg hv hl

theorem wide (h : Design S f floor) :
    UCost.RCost.WideResolver S d a := by
  intro X χ E n m b B C A w hsize hn hm hb hc ha hr hw hwa hB hC hA
  exact UFast.assembled (A := A) h hn hm hc ha hr hsize w hb hw hwa hB hC hA

theorem resolver (h : Design S f floor) :
    UCost.RCost.Resolver S d :=
  UCost.RCost.WideResolver.resolve (a := a) (wide h)

theorem for_class (d p : ℕ) :
    ∃ r : ℕ, ∀ S : Spec, [Work S] →
      (∀ i, (p = 0 ∧ large (S.k i) r) ∨ ringChar (S.k i) = p) →
      UCost.RCost.Resolver S (max 1 d) := by
  obtain ⟨g,hp,hg⟩ := Cost.Integral.universal d p
  refine ⟨threshold g,?_⟩
  intro S _ hL
  have h : Design S g (2^Refined.labels d) :=
    ⟨Fast.labels_pos _,le_max_left ..,le_rfl,fun i => (hg (S.k i)).1,
      fun i => (hg (S.k i)).2.1,fun i => (hg (S.k i)).2.2.1,
      fun i => (hg (S.k i)).2.2.2,fun i => by unfold active; rw [hp]; exact hL i⟩
  intro X χ E n m t b C A w hn hm ht hw
  exact resolver h C A w hn hm ht hw

end UFast

end
