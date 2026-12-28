import WeightedEdmonds.Scaling.Parameters
import WeightedEdmonds.Search.Budget

/-
Starting data for every interior scale can be verified on an exact
polynomial representative. The moving search sees only the retained
layers. Strict separation at the last midpoint handles truncation.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope WSlope.Global WScaling.Interface
open WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n s d N limit count : ℕ}

def point (T : K) (count j : ℕ) := mid T count (min j (count-1)+1)

theorem point_strict (l : Series r T) (j : Fin count) :
    u (edge T count) < u (point T count j.val) := by
  rw [point,min_eq_left (show j.val ≤ count-1 by omega),edge_value,mid_value u T j.isLt,
    zpow_lt_zpow_iff_right_of_lt_one₀ (u.pos_iff.mpr l.nz) l.small]
  omega

variable (l : Series r T) (c : Fin n → k) (p w : Poly n K)
    (hd : 1 ≤ d) (hp : WeightedCube.Table.Bounded d p)
    (B : ℕ → ℕ) (I : Sensors n limit count → Type) (hI : ∀ i, Finite (I i))
    (F : ∀ i, High.Physical s (I i) u i.1.val (l.constants ∘ c) w d (point T count i.2.val)
      (edge T count) (B i.1.val.card)) (he : Weighted.Gauss.norm u (p-w) ≤ u (edge T count))

def Shield.physical (H : ℕ) :
    Shield (l.ramified H) c p d s limit count (point T count) B where
  positive := hd
  hp := hp
  I := I
  finite := hI
  Q i := (F i).tests r (pow_ne_zero _ l.nz) he (point_strict l i.2)
  good i := (F i).tests_good r (pow_ne_zero _ l.nz) he (point_strict l i.2)
  interior i := (F i).tests_interior r (pow_ne_zero _ l.nz) he (point_strict l i.2)

end WScaling.Change.Search

end

/-
Noncircular construction of the numerical search layout. The degrees
and support bounds determine the mesh. The old full-chart numerical
conditions on that mesh determine the guards. Only then is a grid
chosen, allowing a further advance payment for the auxiliary lists.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface
open WeightedCube.Carrier
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k K] {u : Valuation K Γ} {r : Data u k} {T : K} {n s d N size : ℕ}

structure Blueprint (n d : ℕ) (K : Type) [Field K] where
  positive : 1 ≤ d
  limit : ℕ
  width : ℕ
  B : ℕ → ℕ
  large : ∀ j : Slots n limit, (basis K d B j).large
  small : ∀ j : Slots n limit, (basis K d B j).count ≤ width

namespace Blueprint
variable (D : Blueprint n d K)

def height :=
  (Finset.range (D.limit+1)).sup (fun m =>
    (((d+1)^m + m) + D.B m).choose (D.B m) * D.B m)

def firstCost (g : Guard n k) :=
  cost (basis (n := n) (limit := D.limit) K d D.B) +
    Finset.univ.sup (fun j : Slots n D.limit => (basis K d D.B j).cost) +
    (∑ i, g.cost i)

def install (g : Guard n k) (X : Finset k) (hx : D.firstCost g < X.card) :
    Layout n d K k where
  positive := D.positive
  limit := D.limit
  width := D.width
  B := D.B
  large := D.large
  small := D.small
  grid := X
  guards := g
  enough j := lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Finset.le_sup (f := fun i : Slots n D.limit => (basis K d D.B i).cost) (Finset.mem_univ j))
      _) _) hx

variable (l : Series r T) (c : Fin n → k) (q : Family n N k)

abbrev devices (N : ℕ) := Sensors n D.limit (D.height.factorial*N)

abbrev BasisTests (s : ℕ) := Shield (l.ramified D.height) c
  (truncated (T^(2*D.height.factorial)) q) d s D.limit (D.height.factorial*N)
  (point T (D.height.factorial*N)) D.B

def physical (hq : PerDegree d q) (w : Poly n K)
    (I : D.devices N → Type) (hI : ∀ i, Finite (I i))
    (F : ∀ i, WSlope.High.Physical s (I i) u i.1.val (l.constants ∘ c) w d
      (point T (D.height.factorial*N) i.2.val) (edge T (D.height.factorial*N)) (D.B i.1.val.card))
    (he : Weighted.Gauss.norm u (truncated (T^(2*D.height.factorial)) q - w) ≤
      u ((T^(2*D.height.factorial))^N)) :
    D.BasisTests l c q s :=
  Shield.physical l c _ w D.positive (truncated_degree _ hq) _ I hI F
    (by rw [edge_end]; exact he) D.height

end Blueprint
end WScaling.Change.Search

end

/-
A scheduled table carries the simultaneous numerical invariant. Only
the sparse snapshot at the ordinary precision is stored. The reserved
orders and the larger mathematical tables are part of the proof.
-/

noncomputable section
namespace WScaling.Change.Schedule
open MvPolynomial WScaling.Polynomial WSlope.Global WScaling.Interface

variable {k I : Type} [Field k] [Fintype I] {n a d H r M P : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k}
    {f : I → WSlope.Test (Local a d) k}
    {b : Stored n a d (Rows f) k} {x : Fin n → k}

structure Filled (f : I → WSlope.Test (Local a d) k) (F : Poly n k) (p : Weight n)
    (s : State n k) (H r M : ℕ) (b : Stored n a d (Rows f) k) : Prop where
  stored : WScaling.Interface.Matches F p s b
  system : b.chart.sys = canonical b.prec f
  tests : Scheduled f F p s b.chart.point H r M
  cap : H.factorial*s.prec.toNat ≤ M

theorem Filled.strong (h : Filled f F p s H r M b) :
    Strong (systems f) F p s b := by
  have hc := h.tests.final_tick h.cap
  have ht : s.prec.toNat = b.prec := by rw [h.stored.2.1,Int.toNat_natCast]
  rw [ht] at hc
  exact ⟨h.stored,h.system,hc⟩

variable [DecidableEq I] [DecidableEq k] {L : Tasks a n → List (Fin n → k)}

omit [DecidableEq I] [DecidableEq k] in
theorem Filled.explains (h : Filled f F p s H r M b)
    (hd : ∀ i, degreeOf i F ≤ d) (hs : Valid (terms F) p s) (hp : (d : ℤ) < s.prec) :
    Explains f b F p s := ⟨hd,hs,h.strong,hp⟩

theorem Filled.recall (h : Filled f F p s H r M b) (hd : ∀ i, degreeOf i F ≤ d) :
    Fits F p s (WScaling.Interface.recall b) :=
  recall_fits hd h.stored h.strong.usable.2

end WScaling.Change.Schedule

end

/-
Payment of the frozen-state numerical requests from an explicit budget.
The same grid works before and after their values have been selected.
-/

noncomputable section
namespace WScaling.Change.Search
open MvPolynomial WScaling.Polynomial Weighted.Gauss WSlope.Global WScaling.Interface
open WeightedCube.Carrier WeightedCube.Carrier.Plan.Assignment
open scoped Classical

variable {K k Γ : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k K] {u : Valuation K Γ} {r : Data u k} {T : K} {n d a N : ℕ}
    {R : Layout n d K k} {l : Series r T} {q : Family n N k}
    {hq : PerDegree d q} {ha : algebraMap k K = l.base} {hp : 0 < N}

theorem Blueprint.affordable (D : Blueprint n d K) (l : Series r T) (q : Family n N k)
    (hq : PerDegree d q) (ha : algebraMap k K = l.base) (hp : 0 < N)
    (s size : ℕ) (counts degrees : ℕ → ℕ)
    (g : Guard n k) (X : Finset k) (hx : D.firstCost g < X.card)
    (hg : D.firstCost g +
      Weighted.Budget.bill n (D.height.factorial*N) D.limit s d size D.B counts degrees < X.card) :
    ((D.install g X hx).mesh l q hq ha hp).Affordable s size counts degrees := by
  apply Partition.affordable_of_bound
  rw [Fintype.card_fin]
  let z := Weighted.Budget.bill n (D.height.factorial*N) D.limit s d size D.B counts degrees
  change cost (basis (n := n) (limit := D.limit) K d D.B) +
    (fees (g.requests (l.ramified D.height)) + z) < X.card
  rw [Guard.fees,← Nat.add_assoc]
  apply lt_of_le_of_lt _ hg
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _

end WScaling.Change.Search

end
