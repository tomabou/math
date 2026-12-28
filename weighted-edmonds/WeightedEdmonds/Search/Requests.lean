import WeightedEdmonds.Search.Fixed

/-!
# Supplying the auxiliary targets to the sparse search

The polynomial used for the parametrization can be an exact lift of
the polynomial used by the search. Congruence at the finest precision
suffices. The independent point, integral substitutions, scalar basis,
inverse and all probes are constructed before the numerical center and
the punctured carrier are chosen.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Weighted.Gauss Table

variable {Ω L Γ k α ι F : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {j : ℕ → ℕ} [Field F] [Algebra F L] (base : P.ConstantData F)

omit [Fintype Ω] in
theorem middle_le_one {q : ℕ} (hq : q < M.count) : P.u (M.scale q) ≤ 1 := by
  rw [M.scale_eq hq,M.middle q hq]
  calc
    _ ≤ M.ρ ^ (0 : ℤ) := (zpow_le_zpow_iff_right_of_lt_one₀ M.pos M.small).mpr (by omega)
    _ = 1 := zpow_zero _

theorem free_table (x : State Ω L α) (h : P.Terminal x)
    (small : ∀ j, (P.a j).count ≤ P.width) (T : Finset Ω) (hT : T.card ≤ U.limit)
    (q : ℕ) :
    Extends P.u T (x.refs (U.idx T)) P.n x.center P.p (M.scale q) := by
  have ho (i : α) (hi : (P.a i).A = T) :
      Extends P.u T (x.refs i) P.n x.center P.p (M.scale q) := by
    subst T
    have hw : (P.a i).A.card ≤ P.width := by
      apply le_trans _ (small i)
      rw [Observer.count,Fintype.card_sum,Fintype.card_coe]
      exact Nat.le_add_left _ _
    exact P.terminal_union x h i _ hw _ (U.scaleBound _)
  exact ho _ (U.covers T hT)

include base in
theorem requested (small : ∀ j, (P.a j).count ≤ P.width)
    (hj : Monotone j) (d R : ℕ → ℕ)
    (pStar : MvPolynomial Ω L) (hp : Bounded P.n pStar)
    (hu : norm P.u pStar ≤ 1) (hc : norm P.u (pStar-P.p) ≤ P.u P.s)
    (model : ∀ x, P.Legal x → P.Terminal x → ∀ T : Finset Ω, T.card ≤ U.limit →
      Nonempty (Vars.Presentation (pureRows T (x.refs (U.idx T)) P.n x.center pStar)
        (d T.card) (R T.card)))
    (hsize : ∀ i m, m ≤ j i →
      (2+(R (j (i+1))+P.n*j i).choose (P.n*j i)) ^ (U.degree m) <
        2 ^ (j (i+1)-j i)) :
    M.Requested j (probeSize P.n U.degree) (probeDegree P.n U.degree) := by
  intro x hx ht i T J q hJ he hT hg hq
  have hle : j i ≤ T.card := he.symm ▸ hj (Nat.le_succ i)
  obtain ⟨g⟩ := model x hx ht T hT
  have hs (m : ℕ) (hm : m ≤ j i) :
      (2+(R T.card+P.n*j i).choose (P.n*j i)) ^ (U.degree m) < 2 ^ J.card := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
    rw [he]
    exact hsize i m hm
  have hz := Carrier.pool U.degree (j i) (fun m hm =>
    one_list P.r T J (x.refs (U.idx T)) P.n x.center P.p pStar hJ P.hs
      (U.scaleBound _) (M.middle_le_one hq) (base.center_bound hx) hp hu hc
      (M.free_table x ht small T hT q) g (hs m hm))
  obtain ⟨S,hfin,hsz,hdeg,grant⟩ := hz
  refine ⟨S,hfin,hsz.trans (cap_bound sizeOne _ _ hle),
    fun a ha => (hdeg a ha).trans (cap_bound degreeOne _ _ hle),?_⟩
  intro y _ A V _ _ hA hJ' _ hm
  exact grant A.card hA y.center A V (Nat.mul_le_mul_left _ hA) hJ' hm

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# All §28 targets for the scaled determinant in a concrete layout

Taking a true lift here is internal to the correctness argument. The
numerical probes still refer only to the truncated layers.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial Weighted.Gauss WScaling.Polynomial WScaling.Change WScaling.Change.Search
open WScaling.Interface WSlope.High WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {m d N s floor : ℕ}
    {F : Poly m k} {p : WScaling.Weight m} {v : WScaling.State m k}
    (l : Series r T)

variable [Infinite K] [Algebra k K] (ha : algebraMap k K = l.base)
    (M : Square N k) (A : Fin m → Square N k) (hr : ∀ i, (A i).rank ≤ d)
    (hv : WScaling.Valid (terms (pencil M A).det) p v)
    (hd : ∀ i, degreeOf i (pencil M A).det ≤ d)
    (P : ℕ) (hp : 0 < P) (R : Layout m d K k)

include hr hv in
theorem all_requests (s : ℕ) (hm : Monotone R.B) :
    (R.mesh l (current (pencil M A).det p v.mu P)
      (current_degree hd _ _ _) ha hp).Requested (sequence d (s+1) R.B)
        (probeSize d R.B) (probeDegree d R.B) := by
  let q := current (pencil M A).det p v.mu P
  let hq := current_degree hd p v.mu P
  let l' := l.ramified R.height
  let W := R.mesh l q hq ha hp
  let base := R.constant l' q hq ha
  exact W.requested base R.small (mono _ _ _) (response d) (orbit d)
    (actual l' (pencil M A).det p v) (actual_degree l' p v hd)
    (unit_old l' hv).le (agrees l' ha hv P)
    (fun x _ _ S _ ↦ real_chart l' M A hr p v S _ _)
    (space d (s+1) R.B hm)

end Weighted.Capacity

end

/-!
# Uniform parameters for all retained states
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial WSlope WSlope.Global WSlope.Param WScaling.Change.Search Weighted.Budget
open scoped Classical

variable {K k I : Type} [Field K] [Field k] [Fintype I] {s d m floor : ℕ}

/-- The mesh denominator is the factorial of this bound. -/
def height (s d floor : ℕ) : ℕ :=
  (Finset.range (limit s d floor+1)).sup (changes d floor)

theorem reaches (s d floor : ℕ) : floor ≤ height s d floor := by
  have h : changes d floor 0 ≤ height s d floor :=
    Finset.le_sup (f := changes d floor) (Finset.mem_range.mpr (Nat.succ_pos _))
  have hp : 0 < rows d (degree d floor) 0 := Nat.choose_pos (Nat.le_add_left ..)
  exact (degree_floor d floor 0).trans ((Nat.le_mul_of_pos_left _ hp).trans h)

variable (f : I → Test (Local s d) k) (hf : LowDegree f floor)

include hf in
theorem rows_floor (i : I × Internal f) :
    (Raw.boxTests f i).totalDegree ≤ floor :=
  symbolic_inner (f i.1) (hf i.1) i.2.val

include hf in
theorem rows_budget (t : ℕ) (i : I × Internal f) :
    (Raw.boxTests f i).totalDegree ≤ degree d floor t :=
  (rows_floor f hf i).trans (degree_floor ..)

include hf in
theorem rows_height (i : I × Internal f) :
    (Raw.boxTests f i).totalDegree ≤ height s d floor :=
  (rows_floor f hf i).trans (reaches ..)

def chartCost (s d floor : ℕ) := d*degree d floor (limit s d floor)

theorem chart_le (hd : 1 ≤ d) {t : ℕ} (ht : t ≤ limit s d floor) :
    d*degree d floor t ≤ chartCost s d floor :=
  Nat.mul_le_mul_left _ (degree_mono _ _ hd ht)

end Weighted.Capacity

end

noncomputable section
namespace Weighted.Capacity
open WeightedCube.Carrier

def supplement (m P s d floor n : ℕ) :=
  Weighted.Budget.bill m ((height s d floor).factorial * P) (limit s d floor)
    s d n (degree d floor) (probeSize d (degree d floor)) (probeDegree d (degree d floor))

end Weighted.Capacity

end

/-!
# A grid bound fixed before the numerical data

The extra charge is for all targets including the high-degree minor
tests. The initial chart charge includes the probes at every sample of
the original full polynomial, including nonsimple blocks.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial Weighted.Gauss WScaling.Polynomial WScaling.Change WScaling.Change.Search
open WScaling.Interface WSlope.High WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {m d N s floor : ℕ}
    {F : Poly m k} {p : WScaling.Weight m} {v : WScaling.State m k}
    (l : Series r T)

open Weighted.Budget

def places (m L : ℕ) := (L+1) * (m+1)^L

variable (D : Blueprint m d K)

private theorem consistent {I : Type} (a b : Fintype I) :
    @Fintype.card I a = @Fintype.card I b := by rw [Subsingleton.elim a b]

theorem standard_charge (K : Type) [Field K] (A : Finset (Fin m)) (d B : ℕ) :
    (standardObserver K d A B).cost =
      d * ((((d+1)^A.card + A.card) + B).choose B * B) := by
  rw [Observer.cost,standard_rows]
  have he : Fintype.card (WeightedCube.Carrier.Rows A d ⊕ A) = (d+1)^A.card + A.card :=
    Plan.Assignment.entry_card d A
  rw [← he,Nat.mul_left_comm d]
  apply congrArg (fun n ↦ (n + B).choose B * (d*B))
  exact consistent _ _

theorem one_charge (i : Slots m D.limit) :
    (basis K d D.B i).cost ≤ d*D.height := by
  have h : (((d+1)^(cuts i).card + (cuts i).card) + D.B (cuts i).card).choose
      (D.B (cuts i).card) * D.B (cuts i).card ≤ D.height :=
    Finset.le_sup (f := fun j ↦ (((d+1)^j + j) + D.B j).choose (D.B j) * D.B j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (cuts_le i)))
  rw [basis,standard_charge]
  exact Nat.mul_le_mul_left d h

theorem initial_charge (g : Guard m k) :
    D.firstCost g ≤ places m D.limit * (d*D.height) + d*D.height + (∑ i, g.cost i) := by
  unfold Blueprint.firstCost
  refine Nat.add_le_add (Nat.add_le_add ?_ (Finset.sup_le (fun i _ ↦ one_charge D i))) le_rfl
  exact (total _ (one_charge D)).trans (Nat.mul_le_mul_right _ (slots_bound _ _))

end Weighted.Capacity

end
