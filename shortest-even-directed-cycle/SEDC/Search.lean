import SEDC.Presentation
import WeightedEdmonds.Algorithm.Resolver

/-!
# Reusing the weighted common-center search

The search theorem in `WeightedEdmonds.Search.Requests` takes a
presentation of the exact rows, without a determinantal hypothesis.
Here the degree of that presentation may be an arbitrary function of
the block size. The orbit bound, the search program and the charges for
its probes and updates are unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Search

open MvPolynomial Weighted.Gauss WScaling.Polynomial WScaling.Change WScaling.Change.Search
open WScaling.Interface WSlope.High WeightedCube.Carrier Weighted.Capacity
open scoped Classical

/-- A statement about proof-only coefficient functions. In particular
neither the parameters nor the witness for any local chart is an input. -/
def Presents {k : Type} [Field k] {m : ℕ} (d : ℕ) (G : Poly m k) : Prop :=
  ∃ D : ℕ → ℕ, ∀ {L : Type} [Field L] [Infinite L] (φ : k →+* L) (T : L)
    (p : WScaling.Weight m) (μ : ℤ) (S R : Finset (Fin m)) (b : Fin m → L),
      Nonempty (WeightedCube.Vars.Presentation
        (pureRows S R d b (profile T p μ (map φ G))) (D S.card) (orbit d S.card))

theorem presents_F (n : ℕ) (k : Type) [Field k] [CharP k 2] : Presents 4 (F n k) := by
  refine ⟨Chart.response, ?_⟩
  intro L _ _ φ T p μ S R b
  letI : CharP L 2 := charP_of_injective_ringHom φ.injective 2
  rw [map_F]
  exact Chart.rows S R b (T ^ (-μ)) (fun j => T ^ (p j))

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {m d s : ℕ}
    {G : Poly m k} {p : WScaling.Weight m} {v : WScaling.State m k}
    (l : Series r T) [Infinite K] [Algebra k K] (ha : algebraMap k K = l.base)

theorem requests (hr : Presents d G) (hv : WScaling.Valid (terms G) p v)
    (hd : ∀ i, degreeOf i G ≤ d) (P : ℕ) (hp : 0 < P) (R : Layout m d K k)
    (s : ℕ) (hm : Monotone R.B) :
    (R.mesh l (current G p v.mu P)
      (current_degree hd _ _ _) ha hp).Requested (sequence d (s+1) R.B)
        (probeSize d R.B) (probeDegree d R.B) := by
  obtain ⟨D,hD⟩ := hr
  let q := current G p v.mu P
  let hq := current_degree hd p v.mu P
  let l' := l.ramified R.height
  let W := R.mesh l q hq ha hp
  let base := R.constant l' q hq ha
  exact W.requested base R.small (mono _ _ _) D (orbit d)
    (actual l' G p v) (actual_degree l' p v hd)
    (unit_old l' hv).le (agrees l' ha hv P)
    (fun x _ _ S _ => hD l'.base _ p v.mu S _ _)
    (space d (s+1) R.B hm)

end SEDC.Search

end

noncomputable section
set_option autoImplicit false

namespace SEDC.Search

open Weighted.Capacity WeightedCube.Carrier MvPolynomial Weighted.Gauss
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WScaling.Interface
open WScaling.Change.Schedule WSlope.Global Cost ValueSearch ValueSearch.Pencil
open scoped Classical

variable {K k L Γ : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {H : K → ℕ} [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) [Algebra k L] [Infinite L]
    (ha : algebraMap k L = l.base) {m d s floor size g : ℕ}
    {G : Poly m k} {p : WScaling.Weight m} {v : WScaling.State m k}
    (hr : Presents d G)
    (hv : WScaling.Valid (terms G) p v)
    (hd : ∀ i, degreeOf i G ≤ d)
    (hs : 0 < s) (h1 : 1 ≤ d)
    (guard : Guard m k)
    (hy : (blueprint L m s d floor h1).firstCost guard < (gridSet H g : Finset k).card)

/-- Install the presentations into the existing finite collection of
auxiliary tests. All its other fields use the original bounds. -/
def pool (P : ℕ) (hp : 0 < P)
    (hg : (blueprint L m s d floor h1).firstCost guard + fee m P s d floor size < g)
    (prep : ((installed h1 guard hy).mesh l (current G p v.mu P)
      (current_degree hd _ _ _) ha hp).Prepared s size) :
    Pooled (installed h1 guard hy) l (current G p v.mu P)
      (current_degree hd _ _ _) ha hp s where
  s := s
  size := size
  counts := probeSize d (degree d floor)
  degrees := probeDegree d (degree d floor)
  positive := hs
  j := sizes s d floor
  mono := sizes_mono s d floor
  large := show (schema s d floor).cutoff ≤ scanWidth s d floor from le_max_left ..
  deep := le_rfl
  cover := le_rfl
  grow := sizes_grow s d floor
  increasing := degree_mono d floor h1
  prepared := prep
  enough := (blueprint L m s d floor h1).affordable l _ (current_degree hd _ _ _) ha hp s size
    (probeSize d (degree d floor)) (probeDegree d (degree d floor)) guard _ hy
      (by
        rw [grid_card]
        exact lt_of_le_of_lt (Nat.add_le_add_left (fee_covers m P s d floor size) _) hg)
  requests := requests l ha hr hv hd _ hp _ s (degree_mono _ _ h1)

end SEDC.Search

end

noncomputable section
set_option autoImplicit false

namespace SEDC.Search

open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open WSlope.Global Fast UFast Cost.Integral WScaling.Change.Search Weighted.Capacity
open scoped Classical

variable {S : Spec} [Work S] {X : Type} {χ : X → S.I} {E : Env S χ}
    {n : X → ℕ} {a d ℓ floor : ℕ}
    {g : (x : X) → Poly (n x) (S.k (χ x))} {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}
    {f : Cost.Integral.Family a d ℓ}
    {z : (x : X) → Row (n x) (S.k (χ x))}

/-- Select a new common test point from one charged current evaluator.
This is the interface used by both digit changes and precision cuts. -/
theorem select (h1 : 1 ≤ d) (ha : 0 < a)
    (hf : ∀ i, WSlope.Param.LowDegree (specialize (S.k i) f) floor)
    (hL : Stable S f) (hn : N E n)
    (hr : ∀ x, Presents d (g x))
    (hv : ∀ x, Valid (terms (g x)) (p x) (s x))
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d)
    (h : Bundle E g p s)
    (hp : ∀ x, (d:ℤ) < (s x).prec) (hs : ∀ x, (s x).prec.toNat ≤ 2*seed (n x) d)
    (hz : UCost.RCost.Center E z)
    (hg : ∀ x, Reserve (specialize (S.k (χ x)) f) (g x)
      (p x) (s x) (z x) (reserveSize a d floor (n x))) :
    Emits E (fun x => TestPoint a d (g x) (p x) (s x)) := by
  letI : ∀ i, Infinite (S.k i) :=
    fun i => Infinite.of_injective (grid (S.H i)) (grid_inj (S.H i) (S.k i))
  letI : ∀ i, Infinite (Time.Q (S.k i)) := fun i =>
    Infinite.of_injective (Time.model (S.k i)).base (Time.model (S.k i)).base.injective
  let b := fun x => book (specialize (S.k (χ x)) f) (g x) (p x) (s x) (z x)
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

  let size := Nat.card (Address f)
  obtain ⟨y,R,hy',_,hresult,_⟩ := UValueSearch.chooseSetting (S := S)
    (n := n) (d := d) (prec := fun x => (s x).prec.toNat) (g := t)
    (top := top) (χ := χ) (E := E)
    (L := fun i => Time.Q (S.k i)) (Γ := fun _ => Time.Group)
    (u := fun i => Time.valuation (S.k i)) (res := fun i => Time.data (S.k i))
    (T := fun i => Time.t (S.k i) ^ (2 * (height a d floor).factorial))
    (fun i => (Time.model (S.k i)).ramified (height a d floor))
    (fun _ => rfl) h1 hn h.prec hcost
    (q := fun x => current (g x) (p x) (s x).mu (s x).prec.toNat)
    (guard := G) (b := ValueSearch.Pencil.depth a d floor)
    (limit := Weighted.Capacity.limit a d floor) (width := scanWidth a d floor)
    (degree := degree d floor) (units := ValueSearch.Pencil.units a d floor size)
    (height := height a d floor) (a := a)
    (fun e => h.eval e) test hstart htop hbound
    (fun x => Outcome (specialize (S.k (χ x)) f) (b x))
    (fun x => ValueSearch.installReady (f := specialize (S.k (χ x)) f) (store := b x)
      (q := current (g x) (p x) (s x).mu (s x).prec.toNat)
      (blueprint (Time.Q (S.k (χ x))) (n x) a d floor h1) (G x) (hy x)
      (pool (p := p x) (v := s x) (floor := floor) (size := size)
        (Time.model (S.k (χ x))) rfl (hr x) (hv x) (hd x) ha h1 (G x) (hy x)
        _ (hpos x) (hc x) (by unfold size; rw [← count_rows (hL (χ x))]; exact prep x)) (he x) (hc x))
  refine ⟨y,hy',?_⟩
  intro x
  exact ⟨_,(hresult x).1,(hresult x).2 _ _ _ ((hg x).explains (hd x) (hv x) (hp x) (hs x))⟩

end SEDC.Search

end
