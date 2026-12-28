import WeightedEdmonds.Local.Samples
import WeightedEdmonds.Scaling.Schedules

/-!
# Scheduled chart witnesses over a bounded grid

Both the leading-value task and the local block tasks have grid
witnesses over the working field itself. The scheduled order may have
arbitrarily large binary length relative to the chart degree.
-/

noncomputable section
namespace WScaling.Change.Schedule

open MvPolynomial Weighted.Gauss WSlope.Param WSlope.Global WScaling.Polynomial

variable {K k Γ A I : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {n a d h M R H : ℕ}
    {p : Weight n} {s : State n k} {F : Poly n k} {ε : ℤ}
    {w : (b : ℕ) → Block b (Fin n) → Set (Fin n)} {x θ : Fin n → k}
    {sys : System a d A k} (l : Series r T) (hh : 0 < h)
    (Hf : (clock l h hh).Family F p s d a (pins w x))
    (hs : Valid (terms F) p s) (hd : ∀ i, degreeOf i F ≤ d)
    (m : Fin n) (hε : -1 ≤ ε ∧ ε ≤ 1)
    (hm : M ≤ h*(step d m ε s).prec.toNat)

include Hf hs hd hε hm in
theorem grid_block [Fintype A] (e : Block a (Fin n)) (ord : A → ℕ)
    (href : CertifiedAt sys (stateAt F (weights h (change p m ε))
      (stretch h F (change p m ε) (step d m ε s)) M d θ) e ord)
    (grid : Finset k) (hg : taskCost sys n < grid.card) :
    ∃ z ∈ options w x m grid (some e),
      CertifiedAt sys (stateAt F (weights h (change p m ε))
        (stretch h F (change p m ε) (step d m ε s)) M d z) e ord := by
  let J := assignment m (some e)
  have hj : ∃ (i : Fin J.1.val) (ρ : Fin J.1.val → Option (Fin a)),
      J.2 i = m ∧ Labels e (restrict (blockLabels J.2) ρ) := (assigned_block e m).choose_spec
  obtain ⟨i,ρ,he,hl⟩ := hj
  have ht := Hf J.1.val (Nat.le_of_lt_succ J.1.isLt) J.2
  have hn := ht.next_matches hs hd ρ i hε
  rw [he,dataset_eq,dataset_eq] at hn
  have hv := valid h (step_valid m hs (terms_bounded hd) hε ht.stage.margin)
  have hb := l.certificate_budget hv hd (pin_degree _ _) hl href (shorten l hm hn)
  obtain ⟨z,hz,ho⟩ := budget_hit _ hb grid ((le_max_right _ _).trans_lt hg)
  exact ⟨_,pinList_has hz,ho⟩

end WScaling.Change.Schedule

end

/-!
# Physical inputs for the entire old mesh

The original profile is interpreted at the common ramified time. Its
retained observations are thus covered by the certificate of the odd
sample at the finer time scale. The normalization orders are the ones
witnessed by that certificate.
-/

noncomputable section
namespace WSlope.High

open Global MvPolynomial Weighted.Gauss WScaling.Change WScaling.Change.Search
  WScaling.Change.Schedule WScaling.Polynomial
open scoped Classical

variable {K k Γ ι : Type} [Field K] [Field k] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {H M R n s d B : ℕ}
    {F : Poly n k} {p : WScaling.Weight n} {v : WScaling.State n k}
    {f : ι → Test (Local s d) k} {θ : Fin n → k}

variable (l : Series r T) (hv : WScaling.Valid (terms F) p v)

theorem ramified_actual (F : Poly n k) (p : WScaling.Weight n) (v : WScaling.State n k)
    (H : ℕ) :
    actual l F (weights (2*H.factorial) p) (stretch (2*H.factorial) F p v) =
      actual (l.ramified H) F p v :=
  (stretch_profile (2*H.factorial) l.nz (MvPolynomial.map l.base F) p v.mu).symm

include hv in
theorem ramified_over (H : ℕ) :
    Over (l.ramified H).emb.fieldRange
      (actual l F (weights (2*H.factorial) p) (stretch (2*H.factorial) F p v)) := by
  rw [ramified_actual,actual,← (l.ramified H).profile_lift hv]
  exact (l.ramified H).over_eval _

theorem point_eq (T : K) {N : ℕ} (j : Fin N) :
    Search.point T N j.val = T ^ (2*j.val+1) := by
  simp only [Search.point,mid,Nat.add_sub_cancel,min_eq_left (show j.val ≤ N-1 by omega)]

variable [Fintype ι] (hd : ∀ i, degreeOf i F ≤ d) (h1 : 1 ≤ d)
    (X : Finset k) (hX : d*B < X.card)
    (hB : ∀ i, (Raw.boxTests f i).totalDegree ≤ B)
    (hH : ∀ i, (Raw.boxTests f i).totalDegree ≤ H)
    (hc : Scheduled f F p v θ H R M) (hM : H.factorial*v.prec.toNat ≤ M)

include hv hd h1 hX hB hH hc hM in
theorem physical_sample (A : Finset (Fin n)) (j : Fin (H.factorial*v.prec.toNat)) :
    Nonempty (Physical s (ι × Internal f) u A (l.constants ∘ θ)
      (actual (l.ramified H) F p v) d (Search.point T (H.factorial*v.prec.toNat) j.val)
      (edge T (H.factorial*v.prec.toNat)) B) := by
  rw [point_eq T j,← ramified_actual l F p v H]
  choose ord h using (hc.midpoints hM j).2
  exact ⟨certified_physical l (valid _ hv) hd h1 X hX hB hH
    (ramified_over l hv H) A j.isLt ord h⟩

end WSlope.High

end

/-!
# The prepared predicate for the actual retained weighted polynomial

The numerical search uses the old layers truncated to v.prec. A valid
binary reserve of local WSlope certificates supplies every high-row
probe and the guard list. The sparse search need only preserve those
guards at its legal centers.
-/

noncomputable section
namespace WScaling.Change.Search.Blueprint

open WSlope WSlope.High WSlope.Global MvPolynomial Weighted.Gauss WScaling.Interface
  WScaling.Polynomial WScaling.Change.Schedule
open scoped Classical

variable {K k Γ ι : Type} [Field K] [Field k] [Algebra k K] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation K Γ} {r : Data u k} {T : K} {M R n s d : ℕ}
    {F : Poly n k} {p : WScaling.Weight n} {v : WScaling.State n k}
    [Fintype ι] {f : ι → Test (Local s d) k} {θ : Fin n → k}

variable (D : Blueprint n d K) (l : Series r T) (ha : algebraMap k K = l.base)
    (hv : WScaling.Valid (terms F) p v) (hd : ∀ i, degreeOf i F ≤ d)
    (X : Finset k) (hX : ∀ m ≤ D.limit, d*(D.B m) < X.card)
    (hB : ∀ m ≤ D.limit, ∀ i, (Raw.boxTests f i).totalDegree ≤ D.B m)
    (hH : ∀ i, (Raw.boxTests f i).totalDegree ≤ D.height)
    (hc : Scheduled f F p v θ D.height R M) (hM : D.height.factorial*v.prec.toNat ≤ M)

def certified : D.BasisTests l θ (current F p v.mu v.prec.toNat) s :=
  D.physical l θ _ (current_degree hd _ _ _)
    (actual (l.ramified D.height) F p v) (fun _ => ι × Internal f) (fun _ => inferInstance)
    (fun i => Classical.choice (physical_sample l hv hd D.positive X
      (hX _ i.1.property) (hB _ i.1.property) hH hc hM i.1.val i.2))
    (combination_close (l.ramified D.height) ha hv v.prec.toNat)

end WScaling.Change.Search.Blueprint

end
