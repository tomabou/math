import FastLDMI.Blocking.FixedLayer

/-! Correctness of the layer selected by the combined search. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


variable {d k : ℕ}

theorem ground_lower
    (lower : (plain (prune M live) univ).distanceAtLeast d) :
    (plain M live).distanceAtLeast d := by
  intro t s ht hs
  exact lower _ _ (prune_tight.mpr ht) hs

theorem ground_shortest
    (h : (plain (prune M live) univ).Shortest d k t s) :
    (plain M live).Shortest d k t s := by
  exact ⟨ground_lower h.lower,prune_tight.mp h.chosen,h.terms,h.flips⟩

theorem ground_stop
    (h : (plain (prune M live) univ).stopped) : (plain M live).stopped := by
  intro t s ht
  exact h t s (prune_tight.mpr ht)

theorem ground_blocked
    (h : ∀ (u : Finset T) (q : Finset I), Reg (prune M live) (axes u q) →
      t ⊆ u → s ⊆ q → u.card = 2 * (k+1) → q.card = (k+1)*d → False) :
    (plain M live).Blocked d k t s := by
  intro u q ht hu hq ha hb
  exact h u q ((plain_tight _ _).mp (prune_tight.mpr ht)).2 hu hq ha hb

theorem unit_move (hc : 0 < cap) (hd : ¬ d*d ≤ bankSize T I)
    (h : (plain (prune M live) univ).Shortest d 1 t s) :
    Good M live cap ⟨⟨d,1⟩,t,s⟩ := by
  refine ⟨Nat.one_pos, hc, ground_shortest h, ?_⟩
  exact fun _ hlt => (hd (small_iff.mp hlt)).elim

theorem bulk_move (hc : 0 < cap)
    {u : Finset T} {q : Finset I}
    (h : (plain (prune M live) univ).Shortest d 1 u q)
    (hw : Regions.Win (prune M live) d cap k t s) :
    Good M live cap ⟨⟨d,k⟩,t,s⟩ := by
  have hm : 0 < k := hw.gains hc u q ((plain_tight _ _).mp h.chosen).2 h.terms
    (by simpa using h.flips)
  have ht : (plain (prune M live) univ).tight t s :=
    (plain_tight _ _).mpr ⟨subset_univ _,hw.regular⟩
  refine ⟨hm, hw.limit, ground_shortest ?_, fun hcheap _ => ground_blocked (hw.blocked hcheap)⟩
  exact ⟨h.lower,ht,hw.terms,hw.pairs⟩

theorem scan_one {p : Seed} (hy : Root.Rate p ε Y) (_he : 0 < ε) {b : ℕ}
    (hb : (b:ℝ) ≤ 400000000 * base n ε) :
    (b:ℝ) ≤ scanRate Y ε * base n ε := by
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (base_nonneg n ε))
  have := Regions.constant_pos hy
  unfold scanRate
  exact le_add_of_nonneg_right (by positivity)

theorem scan_many {p : Seed} (hy : Root.Rate p ε Y) (he : 0 < ε) {b z : ℕ} (hk : 0 < k)
    (hb : (b:ℝ) ≤ 400000000 * base (width T I) ε)
    (hz : (z:ℝ) ≤ Regions.constant Y ε * Root.scale (Regions.dimension (bankSize T I)) k ε) :
    ((b+z:ℕ):ℝ) ≤ scanRate Y ε * ((Nat.sqrt k:ℝ) * base (width T I) ε) := by
  have hf : (1:ℝ) ≤ Nat.sqrt k := by exact_mod_cast sqrt_pos hk
  have hf' := mul_le_mul_of_nonneg_right hf (base_nonneg (width T I) ε)
  have hz' := hz.trans (search_extra_cost he hy hk)
  rw [Nat.cast_add]
  unfold scanRate
  linarith

theorem search_spec (tt : Axis T) (ii : Axis I) (h : Realizes g ε X Y C D)
    (hM : Alt M) (live : Finset T) (hc : 0 < cap) :
    let y := search g tt ii M live cap
    Found M live cap y.value ∧
      (y.cost:ℝ) ≤ scanRate Y ε * ((factor y.value:ℝ)*base (width T I) ε) := by
  let z := HI.Code.standard tt ii
  let A := prune M live
  have hA : Alt A := prune_alt hM
  have hz := z.certified HI.Code.enough hA
  have hc0 := search_ground_cost (tt:=tt) (ii:=ii) (M:=M) (live:=live) h.positive hM
  have hm := (materialize_spec (tt:=tt) (ii:=ii) (M:=M) (live:=live)).1
  simp only [search,hm] at hc0 ⊢
  generalize hx : (HI.Code.standard tt ii).shortest (prune M live) = r
  change z.shortest A = r at hx
  rw [hx] at hz
  cases r with
  | none =>
    have stop := hz
    refine ⟨.none (ground_stop stop),?_⟩
    simp only [factor, Nat.cast_one, one_mul]
    exact scan_one h.thin h.positive hc0
  | some answer =>
    obtain ⟨v,F⟩ := answer
    obtain ⟨hv,hf,hl⟩ := hz
    dsimp only
    split
    · rename_i small
      obtain ⟨hw,ht⟩ := Regions.blocking_spec z.axis tt ii z.reserve 0
        h.thin h.positive cap hf hl (by rw [pow_two]; exact small)
      have hgood := bulk_move hc hv hw
      refine ⟨.some hgood, ?_⟩
      rw [Axis.length_eq] at ht
      exact scan_many h.thin h.positive hgood.positive hc0 ht
    · rename_i large
      have hlarge : ¬ v.distance * v.distance ≤ bankSize T I := by
        rwa [Axis.length_eq] at large
      refine ⟨.some (unit_move hc hlarge hv),?_⟩
      simp only [factor,Nat.sqrt_one,Nat.cast_one,one_mul]
      exact scan_one h.thin h.positive hc0

end
end FastLDMI.Blocking.Fixed
