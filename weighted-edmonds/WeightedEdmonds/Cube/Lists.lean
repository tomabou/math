import WeightedEdmonds.Cube.Selection
import WeightedEdmonds.Local.Reduction

/-!
# One list for all possible target cardinalities

Only the cardinality of the small set affects its observation degree.
The jet order is fixed for the whole stage. A union over these
cardinalities gives one target list independent of the eventual small
set and free carrier.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier

open MvPolynomial Weighted.Gauss Table

variable {Ω K Γ : Type} [DecidableEq Ω] [Field K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {T J W : Finset Ω} {n : ℕ} {b : Ω → K} {p : MvPolynomial Ω K}
    {t : K} {D B : ℕ}

def cap (cost : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) (deg : ℕ → ℕ) (l : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (l+1), ∑ m ∈ Finset.range (l+1), cost n l (n*a) (deg m)

def probeSize := cap sizeOne

def probeDegree := cap degreeOne

theorem cap_bound (cost : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) (deg : ℕ → ℕ)
    {a l : ℕ} (h : a ≤ l) :
    (∑ m ∈ Finset.range (a+1), cost n l (n*a) (deg m)) ≤ cap cost n deg l := by
  have hz : a ∈ Finset.range (l+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hu : Finset.range (a+1) ⊆ Finset.range (l+1) :=
    Finset.range_mono (Nat.succ_le_succ h)
  exact (Finset.sum_le_sum_of_subset hu).trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le
      (∑ m ∈ Finset.range (l+1), cost n l (n*j) (deg m))) hz)

theorem Grants.mono {S S' : Set (MvPolynomial (Rows T n ⊕ T) K)}
    (h : Grants u T J W n b p t D B S) (hs : S ⊆ S') : Grants u T J W n b p t D B S' :=
  fun c A V hA hJ h' => h c A V hA hJ (fun _ hf => h' _ (hs hf))

theorem pool (deg : ℕ → ℕ) (a : ℕ)
    (h : ∀ m ≤ a, ∃ S : Set (MvPolynomial (Rows T n ⊕ T) K), S.Finite ∧
      S.ncard ≤ sizeOne n T.card D (deg m) ∧
      (∀ f ∈ S, f.totalDegree ≤ degreeOne n T.card D (deg m)) ∧
      Grants u T J W n b p t D (deg m) S) :
    ∃ S : Set (MvPolynomial (Rows T n ⊕ T) K), S.Finite ∧
      S.ncard ≤ ∑ m ∈ Finset.range (a+1), sizeOne n T.card D (deg m) ∧
      (∀ f ∈ S, f.totalDegree ≤ ∑ m ∈ Finset.range (a+1), degreeOne n T.card D (deg m)) ∧
      ∀ m ≤ a, Grants u T J W n b p t D (deg m) S := by
  induction a with
  | zero =>
    obtain ⟨S,hs,hc,hd,hg⟩ := h 0 le_rfl
    exact ⟨S,hs,by simpa using hc,by simpa using hd,fun m hm => Nat.eq_zero_of_le_zero hm ▸ hg⟩
  | succ a ih =>
    obtain ⟨S,hs,hc,hd,hg⟩ := ih (fun m hm => h m (Nat.le_succ_of_le hm))
    obtain ⟨S',hs',hc',hd',hg'⟩ := h (a+1) le_rfl
    refine ⟨S ∪ S',hs.union hs',?_,?_,?_⟩
    · rw [Finset.sum_range_succ]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hc hc')
    · intro f hf
      rw [Finset.sum_range_succ]
      exact hf.elim (fun ha => (hd f ha).trans (Nat.le_add_right _ _))
        (fun ha => (hd' f ha).trans (Nat.le_add_left _ _))
    · intro m hm
      rcases Nat.eq_or_lt_of_le hm with h' | h'
      · subst m
        exact hg'.mono Set.subset_union_right
      · exact (hg m (Nat.le_of_lt_succ h')).mono Set.subset_union_left

end WeightedCube.Carrier

end

/-!
# From normalized block tests to the two pivot hypotheses

Each local normalized block family provides lower injectivity on its
window. If a retained family also contains the resulting coefficient
laws, its translation space has no upper pivot. The nonexceptional
coverage theorem then compares its pivot set to the original window.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Hasse Weighted.Pivot Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H]
    (D : Independent Ω k E H P.n) (s : ℕ)

abbrev BlockTests (I : Type) (T : Finset Ω) (q : ℕ) :=
  WSlope.High.Normalized s I P.r (U.obs x T) (M.scale q) (U.degree T.card)

def Regular (x : State Ω L α) : Prop :=
  ∀ T : Finset Ω, T.card ≤ U.limit → ∀ q < M.count,
    ∃ (I : Type) (G : M.BlockTests (x := x) s I T q), G.detectsAt D.y

variable [IsAlgClosed H]

include h in
omit [Fintype Ω] in
theorem detects_normalized (hs : 0 < s) (hg : M.Regular D s x) :
    M.Detects h D s := by
  intro T hT q hq
  obtain ⟨I,G,hr⟩ := hg T hT q hq
  exact G.window (M.window x h.frozen T hT q).self hs hr

theorem retained_pivots (hs : 0 < s)
    (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    (cov : M.Covered x h.frozen D priority priority_injective s T hT q m)
    {I : Type} (G : M.BlockTests (x := x) s I T q) (hr : G.detectsAt D.y)
    (S : Set (MvPolynomial (Entry (n := P.n) T) E))
    (hc : Closed S) (hg : Graded S)
    (hi : WSlope.High.Third (G.family D.y) ⊆ S)
    (pr : M.Projects x h.frozen D h.first B.small T hT q m (space H hc hg)) :
    letI := Slot.order T P.n
    positions (space H hc hg) ⊆ M.pivots x h.frozen D priority priority_injective T hT q := by
  exact M.passes x h.frozen D priority priority_injective s h.first B.small T hT q m cov
    (space H hc hg) pr (positions_low T P.n s _ (G.retained hs hc hg hr hi))

end WeightedCube.Carrier.Plan.Assignment.Partition

end

/-!
# The retained pivot comparison on the search profile

The input is membership of the actual second and third lists in a
closed graded family. Projection and injectivity on the lower entries
are consequences. The concluding search theorem can use normalized
block families in place of any assumption on pivots or translation
spaces.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Carrier.Plan.Assignment.Partition

open MvPolynomial Module Weighted.Gauss Weighted.Hasse Weighted.Pivot Slot
open scoped Classical

attribute [local instance] testFintype

variable {Ω L Γ k α ι β E H : Type} [Field L] [Field k] [LinearOrderedCommGroupWithZero Γ]
    [Fintype α] [Fintype ι] [LinearOrder Ω] [Fintype Ω] [Fintype β]
    {P : Plan Ω L Γ k α ι} {U : P.Assignment} (M : U.Partition)
    {B : P.ListOfTests β} {x y : State Ω L α} (h : ComparisonPoints B x y)
    [Field E] [Field H] [Algebra k E] [Algebra E H] [IsAlgClosed H]
    (D : Independent Ω k E H P.n) (s : ℕ)

def Preserved (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    {I : Type} (G : M.BlockTests (x := x) s I T q) : Prop :=
  ∀ S : Set (MvPolynomial (Entry (n := P.n) T) E), ∀ hc : Closed S, ∀ hg : Graded S,
    M.second h D T hT q m ⊆ S → WSlope.High.Third (G.family D.y) ⊆ S →
    letI := Slot.order T P.n
    positions (space H hc hg) ⊆ M.pivots x h.frozen D priority priority_injective T hT q

theorem lists (hs : 0 < s) (T : Finset Ω) (hT : T.card ≤ U.limit) (q m : ℕ)
    (cov : M.Covered x h.frozen D priority priority_injective s T hT q m)
    {I : Type} (G : M.BlockTests (x := x) s I T q) (hr : G.detectsAt D.y) :
    M.Preserved h D s T hT q m G := by
  intro S hc hg h₂ h₃
  exact M.retained_pivots h D s hs T hT q m cov G hr S hc hg h₃
    (M.projects_from_second h D T hT q m S hc hg (h₂.trans Algebra.subset_adjoin))

def ListTransfer : Prop :=
  ∀ (T : Finset Ω) (hT : T.card ≤ U.limit) (q : ℕ), q < M.count →
    ∃ (I : Type) (G : M.BlockTests (x := x) s I T q), G.detectsAt D.y ∧
    ∀ m < T.card, ∀ R : Finset Ω,
      U.dominates x y T R (M.window x h.frozen T hT q).left →
      (∀ A ⊆ T, A.card ≤ m → U.dominates x y A R (M.scale q)) →
      M.Preserved h D s T hT q m G → U.dominates x y T R (M.scale q)

omit [IsAlgClosed H] in
theorem regular_of_transfer (ha : M.ListTransfer h D s) : M.Regular D s x := by
  intro T hT q hq
  obtain ⟨I,G,hr,_⟩ := ha T hT q hq
  exact ⟨I,G,hr⟩

theorem advances (hs : 0 < s) (ha : M.ListTransfer h D s) :
    M.Propagates h D s := by
  intro T hT q hq m hm R cov h₁ h₂
  obtain ⟨I,G,hr,ht⟩ := ha T hT q hq
  exact ht m hm R h₁ h₂ (M.lists h D s hs T hT q m cov G hr)

variable (B : P.ListOfTests β)

def LocalLists (j : ℕ → ℕ) : Prop :=
  ∀ (E H : Type) [Field E] [Field H] [Algebra k E] [Algebra E H]
    [IsAlgClosed H] [Algebra k H] [IsScalarTower k E H],
    ∀ D : Independent Ω k E H P.n, ∀ a y, ∀ h : ComparisonPoints B a y,
      M.ListTransfer h D s ∧ M.Certificates a y j

theorem uniform_of_lists {j : ℕ → ℕ} (hs : 0 < s) (hl : M.LocalLists s B j) :
    M.Uniform B s j := by
  intro E H _ _ _ _ _ _ _ D a y h
  obtain ⟨ha,hc⟩ := hl E H D a y h
  have hg := M.regular_of_transfer h D s ha
  exact ⟨M.detects_normalized h D s hs hg,M.advances h D s hs ha,hc⟩

end WeightedCube.Carrier.Plan.Assignment.Partition

end
