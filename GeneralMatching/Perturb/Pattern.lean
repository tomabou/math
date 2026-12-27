import GeneralMatching.Perturb.Span

/-!
補題 9、式 (9)。開いた旧非葉のカットと、未記録辺の座標の線形結合。
開かない部分木での価格の差は根に集約する。
-/
namespace GM
open Finset
noncomputable section
variable {Q : Graph} {F : Tree} {G : Network} {g : Ends} {K : Cycles}
  {A R U T : Nodes} {i j e n : ℕ}

def extraCost (n : ℕ) (R : Nodes) (r : ℕ → ℝ) (e : ℕ) := if e ∈ R then 0 else r (2*n+e)

def changes (F : Tree) (g : Ends) (U : Nodes) (p : ℕ → ℝ) (e : ℕ) :=
  ∑ i ∈ F.I \ U, if Crosses g (F.D i) e then p i else 0

def pattern (F : Tree) (g : Ends) (n : ℕ) (R A U : Nodes) (r : ℕ → ℝ) (e : ℕ) :=
  extraCost n R r e + changes F g U (slice A r) e

theorem pattern_comb (F : Tree) (g : Ends) (n : ℕ) (R A U : Nodes) (a b c : ℕ → ℝ)
    (k : ℝ) (e : ℕ) :
    pattern F g n R A U (fun i => a i + k*(b i-c i)) e =
      pattern F g n R A U a e + k*(pattern F g n R A U b e-pattern F g n R A U c e) := by
  have ex : extraCost n R (fun i => a i+k*(b i-c i)) e =
      extraCost n R a e + k*(extraCost n R b e-extraCost n R c e) := by
    unfold extraCost; split <;> simp
  have ch : changes F g U (slice A (fun i => a i+k*(b i-c i))) e =
      changes F g U (slice A a) e + k*(changes F g U (slice A b) e-changes F g U (slice A c) e) := by
    unfold changes
    rw [←sum_sub_distrib,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold slice; split_ifs <;> simp
  unfold pattern
  rw [ex,ch]; ring

theorem pattern_same (hA : ∀ i ∈ A, i < 2*Q.n) (he : e < Q.m)
    {a b : ℕ → ℝ} (eq : ∀ i < 2*Q.n+Q.m, a i = b i) :
    pattern F g Q.n R A U a e = pattern F g Q.n R A U b e := by
  have es : slice A a = slice A b := by
    funext j; unfold slice; split
    · exact eq j ((hA _ ‹_›).trans_le (Nat.le_add_right ..))
    · rfl
  rw [pattern,pattern,es,extraCost,extraCost,eq _ (Nat.add_lt_add_left he (2*Q.n))]

namespace Tree.Keep

theorem collapse (h : Keep F U) (d : Design F G K) (p : ℕ → ℝ)
    (zero : ∀ e ∈ links h.prune K, charge h.prune G.toEnds p e = 0)
    (ha : e ∈ G.E) (he : External h.prune G.toEnds e) :
    charge h.prune G.toEnds p e =
      p ((upper h.prune G.toEnds).a e) + p ((upper h.prune G.toEnds).b e) := by
  have t := d.restrict h
  have root (v) (hv : v ∈ h.prune.I) : h.prune.height p v = p (h.prune.top v) := by
    rw [←height_root p (index hv)]
    exact t.constant_below p (h.prune.roots (index hv)) (fun j _ hj e hm =>
      zero _ (mem_links.mpr ⟨j,hj,hm⟩)) _ (located hv)
  obtain ⟨hu,hv⟩ := t.ends ha
  rw [outside p he,root _ hu,root _ hv]; rfl

theorem invisible (h : Keep F U) (d : Design F G K) (he : e ∈ links h.prune K)
    (p : ℕ → ℝ) : charge h.prune G.toEnds p e = charge F G.toEnds p e := by
  obtain ⟨j,hj,hm⟩ := mem_links.mp he
  rw [prune_branch] at hj
  obtain ⟨hu,hb⟩ := mem_inter.mp hj
  have z (i) (hi : i ∈ F.I \ U) : (if Crosses G.toEnds (F.D i) e then p i else 0) = 0 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hi
    exact if_neg fun hc => hn (h.closed _ hu
      (crosses_below (F.branch_sub hb) (d.between hb hm) ha hc).1)
  rw [←h.charge_parts,sum_eq_zero z,add_zero]

end Tree.Keep

/-- A certificate read from the update before checking independence. -/
structure Snapshot (F : Tree) (G : Network) (K : Cycles) (R A : Nodes)
    (n : ℕ) (r : ℕ → ℝ) (U T : Nodes) : Prop where
  keep : F.Keep U
  sub : T ⊆ G.E
  ext : Loopless (upper keep.prune G.toEnds) T
  difference : ∃ p : ℕ → ℝ,
    (∀ e ∈ T, charge F G.toEnds p e = extraCost n R r e) ∧
    (∀ e ∈ links keep.prune K, charge F G.toEnds p e = 0) ∧
    (∀ i ∈ F.I, i ∉ U → p i = -slice A r i)

theorem Snapshot.rep {r : ℕ → ℝ} (s : Snapshot F G K R A n r U T) (d : Design F G K) :
    Represent (upper s.keep.prune G.toEnds) T (pattern F G.toEnds n R A U r) := by
  obtain ⟨p,hp,hz,hn⟩ := s.difference
  refine ⟨p,fun e he => ?_⟩
  have hu := s.keep.collapse d p (fun e he => (s.keep.invisible d he p).trans (hz e he))
    (s.sub he) (s.ext _ he)
  have neg : changes F G.toEnds U p e = -changes F G.toEnds U (slice A r) e := by
    rw [changes,changes,←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hn _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]; split <;> simp
  have eq : charge s.keep.prune G.toEnds p e + changes F G.toEnds U p e = extraCost n R r e :=
    (s.keep.charge_parts _ _ e).trans (hp e he)
  rw [pattern,←hu,←eq,neg]; abel

end
end GM
