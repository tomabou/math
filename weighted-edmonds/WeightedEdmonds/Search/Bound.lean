import WeightedEdmonds.Algorithm.Probe
import WeightedEdmonds.Search.Guards
import WeightedEdmonds.Search.Pencil

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WScaling.Change.Search Weighted.Gauss
open scoped Classical
variable {k ι : Type} [Field k] [Fintype ι] {n a d j : ℕ} {g : Poly n k} {p : Weight n} {s : State n k}
    {θ : Fin n → k} {f : ι → WSlope.Test (Local a d) k}

variable {h : ℕ}

omit [Field k] in
theorem horizon_top (h : ℕ) (hs : s.prec.toNat ≤ 2*seed n d) :
    frequency h 0 * s.prec.toNat ≤ horizon h n d := by
  simp only [frequency,pow_zero,one_mul,horizon]
  exact Nat.mul_le_mul_left _ hs

omit [Field k] in
theorem horizon_cap (h : ℕ) (hs : s.prec.toNat ≤ 2*seed n d) :
    h.factorial*s.prec.toNat ≤ horizon h n d := by
  apply le_trans _ (horizon_top h hs)
  apply Nat.mul_le_mul_right
  simp only [frequency,pow_zero,one_mul]
  omega

omit [Field k] in
theorem horizon_end (h : ℕ) (hs : s.prec.toNat ≤ 2*seed n d) :
    s.prec.toNat ≤ horizon h n d :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)).trans (horizon_cap h hs)

theorem Reserve.schedule (hr : Reserve f g p s θ (horizon h n d))
    (hp : 0 < s.prec.toNat) (hs : s.prec.toNat ≤ 2*seed n d) :
    Scheduled f g p s θ h 0 (horizon h n d) := by
  intro i
  exact hr _ (frequency_pos _ _) _ (tick_pos _ hp _)
    ((tick_le _ _ _).trans (horizon_top h hs)) (tick_le _ _ _)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Algebra k K] {u : Valuation K Γ} {r : Data u k} {T : K}

theorem prepare (D : Blueprint n d K) (l : Series r T) (ha : algebraMap k K = l.base)
    (hv : Valid (terms g) p s) (hd : ∀ i, degreeOf i g ≤ d)
    (X : Finset k) (hX : ∀ m ≤ D.limit, d * (D.B m) < X.card)
    (hB : ∀ m ≤ D.limit, ∀ i, (WSlope.Raw.boxTests f i).totalDegree ≤ D.B m)
    (hH : ∀ i, (WSlope.Raw.boxTests f i).totalDegree ≤ D.height)
    (hp : 0 < s.prec.toNat) (hs : s.prec.toNat ≤ 2*seed n d)
    (G : Guard n k) (hg : ∀ y, (∀ i, MvPolynomial.eval y (G.f i) ≠ 0) →
      Reserve f g p s y (horizon D.height n d))
    (Y : Finset k) (hy : D.firstCost G < Y.card) :
    ((D.install G Y hy).mesh l (current g p s.mu s.prec.toNat) (current_degree hd _ _ _) ha hp).Prepared
      a (Nat.card (Rows f)) := by
  intro y hl _ A hA j hj
  let R := D.install G Y hy
  let i : D.devices s.prec.toNat := ⟨⟨A,hA⟩,j,hj⟩
  obtain ⟨x,hx,hok⟩ := R.legal_point (l.ramified R.height) _ (current_degree hd p s.mu s.prec.toNat) hl
  let F := D.certified l ha hv hd X hX hB hH ((hg x hok).schedule hp hs) (horizon_cap _ hs)
  rw [← hx]
  exact ⟨F.I i,F.finite i,F.Q i,le_rfl,F.good i,F.interior i⟩

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WScaling.Change.Search Weighted.Gauss
open scoped Classical
variable {k ι : Type} [Field k] [Fintype ι] {n a d : ℕ} {g : Poly n k} {p : Weight n} {s : State n k}
    {θ : Fin n → k} {f : ι → WSlope.Test (Local a d) k}

variable {h : ℕ}

def book (f : ι → WSlope.Test (Local a d) k) (g : Poly n k) (p : Weight n)
    (s : State n k) (θ : Fin n → k) : Stored n a d (Rows f) k :=
  ⟨s.mu,s.prec.toNat,⟨canonical s.prec.toNat f,θ⟩,snapshot a d θ (current g p s.mu s.prec.toNat)⟩

theorem Reserve.filled (hr : Reserve f g p s θ (horizon h n d))
    (hp : 0 < s.prec.toNat) (hs : s.prec.toNat ≤ 2*seed n d) :
    Filled f g p s h 0 (horizon h n d) (book f g p s θ) :=
  ⟨⟨rfl,(Int.toNat_of_nonneg (show 0 ≤ s.prec by omega)).symm,rfl⟩,rfl,
    hr.schedule hp hs,horizon_cap _ hs⟩

theorem Reserve.explains (hr : Reserve f g p s θ (horizon h n d))
    (hd : ∀ i, degreeOf i g ≤ d) (hv : Valid (terms g) p s)
    (hp : (d:ℤ) < s.prec) (hs : s.prec.toNat ≤ 2*seed n d) :
    Explains f (book f g p s θ) g p s :=
  (hr.filled (by omega) hs).explains hd hv hp

theorem Reserve.evaluates [DecidableEq ι] [DecidableEq k]
    (hr : Reserve f g p s θ (horizon h n d))
    (hd : ∀ i, degreeOf i g ≤ d)
    (hp : 0 < s.prec.toNat) (hs : s.prec.toNat ≤ 2*seed n d) :
    Evaluates (current g p s.mu s.prec.toNat) (recall (book f g p s θ)).sample :=
  ((hr.filled hp hs).recall hd).2.2

end Fast

end

noncomputable section
namespace Fast
open WScaling WScaling.Change WScaling.Change.Schedule WScaling.Interface WScaling.Polynomial
open WSlope.Global MvPolynomial

open WScaling.Change.Search Weighted.Gauss
open scoped Classical
variable {k ι : Type} [Field k] [Fintype ι] {n a d : ℕ} {g : Poly n k} {p : Weight n} {s : State n k}
    {f : ι → WSlope.Test (Local a d) k}

open Weighted.Capacity WSlope.High WeightedCube.Carrier

variable {floor : ℕ}

open Cost
variable {K : Type} [Field K] {H : K → ℕ} [Work H k]

def reserveSize (a d floor n : ℕ) := horizon (height a d floor) n d

def firstPay (f : ι → WSlope.Test (Local a d) k) (floor n : ℕ) :=
  places n (Weighted.Capacity.limit a d floor) * (d*height a d floor) +
    d*height a d floor + bill f n (reserveSize a d floor n)

def gridSize (f : ι → WSlope.Test (Local a d) k) (floor n P : ℕ) :=
  firstPay f floor n + ValueSearch.Pencil.fee n P a d floor (Nat.card (Rows f)) + 1

theorem paid (h1 : 1 ≤ d) (G : Guard n k)
    (hb : (∑ i, G.cost i) ≤ bill f n (reserveSize a d floor n)) (P : ℕ) :
    (blueprint (Time.Q k) n a d floor h1).firstCost G +
      ValueSearch.Pencil.fee n P a d floor (Nat.card (Rows f)) < gridSize f floor n P := by
  apply Nat.lt_succ_of_le
  exact Nat.add_le_add_right ((initial_charge (blueprint (Time.Q k) n a d floor h1) G).trans
    (Nat.add_le_add_left hb _)) _

theorem ready [Infinite k] (h1 : 1 ≤ d) (hf : WSlope.Param.LowDegree f floor)
    (hv : Valid (terms g) p s) (hd : ∀ i, degreeOf i g ≤ d)
    (hp : 0 < s.prec.toNat) (hs : s.prec.toNat ≤ 2*seed n d)
    (G : Guard n k) (hg : ∀ y, (∀ i, MvPolynomial.eval y (G.f i) ≠ 0) →
      Reserve f g p s y (reserveSize a d floor n)) {t : ℕ}
    (hy : (blueprint (Time.Q k) n a d floor h1).firstCost G < (ValueSearch.gridSet H t : Finset k).card) :
    ((ValueSearch.Pencil.installed h1 G hy).mesh (Time.model k)
      (current g p s.mu s.prec.toNat) (current_degree hd _ _ _) rfl hp).Prepared a
        (Nat.card (Rows f)) := by
  let D := blueprint (Time.Q k) n a d floor h1
  obtain ⟨X,hX⟩ := Infinite.exists_subset_card_eq k (chartCost a d floor + 1)
  have hx : ∀ m ≤ D.limit, d*D.B m < X.card := by
    intro m hm
    rw [hX]
    exact Nat.lt_succ_of_le (chart_le h1 hm)
  exact prepare D (Time.model k) rfl hv hd X hx (fun m _ => rows_budget f hf m)
    (rows_height f hf) hp hs G hg (ValueSearch.gridSet H t) hy

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

open WSlope.Global
variable {g : (x : X) → Poly (n x) k} {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) k}
    {a d : ℕ}

open scoped Classical

open WScaling.Change.Search Weighted.Capacity

def TestPoint {k : Type} [Field k] {n : ℕ} (a d : ℕ) (g : Poly n k) (p : Weight n)
    (s : State n k) (y : Row n k) :=
  ∃ w, Light d w ∧ BalancedPins (Time.model k) g p s d a w y

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

open WSlope.Global
variable {M : X → ℕ} {a d : ℕ}

open scoped Classical
variable {ι : Type} [Fintype ι] {f : ι → WSlope.Test (Local a d) k}

theorem size_lead (f : ι → WSlope.Test (Local a d) k) (n M : ℕ) :
    n*d < side f n M :=
  (show n*d ≤ taskCost (canonical 0 f) n from le_max_left _ _).trans_lt (side_large f n M 0)

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

open WSlope.Global WSlope.Param
open scoped Classical
variable {d : ℕ}

theorem labels_pos (d : ℕ) : 0 < Refined.labels d := by
  unfold Refined.labels sizeForRank logSize
  split_ifs <;> omega

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ}

open WSlope.Global WSlope.Param
open scoped Classical
variable {a d ℓ floor : ℕ} {f : Index ℓ (Local a d) → WSlope.Test (Local a d) k}

def policy (H : K → ℕ) [Work H k] {ι : Type} [Fintype ι]
    (f : ι → WSlope.Test (Local a d) k) (floor : ℕ) {n : ℕ} (g : Poly n k) :
    RCost.Policy d g where
  good := fun _ p s θ => Firm H f g p s (reserveSize a d floor n) θ
  promote := fun _ _ _ _ _ _ h => ⟨h.1.twice,h.2⟩

end Fast

end
