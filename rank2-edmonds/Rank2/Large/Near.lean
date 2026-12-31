import Rank2.Large.Pack

/-! Consequences of near-tightness of two dual cuts. The two ranks are
compared at two colour counts differing by two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset
variable {E : Type} [DecidableEq E] {G : Ground E} {S A B U : Finset E}
  {c η K : ℕ} {I : Fin c → Finset E} {J : Fin (c+2) → Finset E}

/-- The arithmetic core of the density argument, with differences cleared. -/
theorem cut_cross (G : Ground E) (S : Finset E) (hb : B ⊆ S) (hu : U ⊆ S) (c : ℕ) :
    cut G S c (B ∪ U) + cut G S (c+2) (B ∩ U) + 2 * G.r (B ∪ U) ≤
    cut G S c B + cut G S (c+2) U + 2 * G.r B := by
  have h₁ := card_sdiff_add_card_eq_card (union_subset hb hu)
  have h₂ := card_sdiff_add_card_eq_card ((inter_subset_left (s₂ := U)).trans hb)
  have h₃ := card_sdiff_add_card_eq_card hb
  have h₄ := card_sdiff_add_card_eq_card hu
  have h₅ := card_union_add_card_inter B U
  have h₆ := G.submod B U
  have h₇ := Nat.mul_le_mul_left c h₆
  unfold cut
  rw [Nat.mul_add, Nat.mul_add] at h₇
  simp only [Nat.add_mul]; omega

theorem cut_reverse (h : Near G S η I B) (k : Near G S η J U) :
    (U \ B).card ≤ (c+1)*η := by
  have h₁ := cut_cross G S h.subset k.subset c
  have h₂ := h.dual (B ∪ U)
  have h₃ := k.dual (B ∩ U)
  have h₄ : G.r (B ∪ U) ≤ G.r B + η := by omega
  have h₅ := Nat.mul_le_mul_left c h₄
  rw [Nat.mul_add] at h₅
  have h₆ := card_sdiff_add_card_eq_card h.subset
  have h₇ := card_sdiff_add_card_eq_card (union_subset h.subset k.subset)
  have h₈ := card_union_add_card_inter U B
  rw [union_comm U B] at h₈
  have h₉ := card_sdiff_add_card_inter U B
  unfold cut at h₂
  rw [Nat.add_mul,one_mul]
  omega

theorem cut_shrink (h : Near G S η I B) (k : Near G S η J U) :
    cut G S (c+2) (B ∩ U) ≤ total J + 2*η := by
  have h₁ := cut_cross G S h.subset k.subset c
  have h₂ := h.dual (B ∪ U)
  have h₃ := k.gap
  have h₄ : G.r B ≤ G.r (B ∪ U) := G.mono subset_union_left
  omega

theorem Near.rank_le (h : Near G S η I B) : c*G.r B ≤ S.card + η := by
  have h₁ := h.gap
  have h₂ := h.feasible.size
  unfold cut at h₁
  omega

/-- Restrict the (c+2)-packing to the dense part. The deficit is across
all colours combined. -/
theorem dense_cover (h : Near G S η I B) (k : Near G S η J U) :
    let A := B ∩ U
    (c+2)*G.r A ≤ total (fun i => J i ∩ A) + 2*η := by
  intro A
  have h₁ : cut G S (c+2) A ≤ total J + 2*η := cut_shrink h k
  have h₂ := (k.feasible.outside A).size
  have h₃ : total (fun i => J i \ A) + total (fun i => J i ∩ A) = total J := by
    rw [total,total,← sum_add_distrib]
    exact sum_congr rfl fun i _ => card_sdiff_add_card_inter _ _
  unfold cut at h₁
  omega

theorem thin_cover (h : Near G S η I B) :
    ∃ D : Fin c → Finset E, Pack (G.contract B) (S \ B) D ∧
        (∀ i, D i ⊆ I i \ B) ∧ (S \ B).card ≤ total D + η := by
  obtain ⟨D,hD,hs,hc⟩ := h.feasible.contract B
  have ho := h.gap
  unfold cut at ho
  exact ⟨D,hD,hs,by omega⟩

/-- Telescoping average with natural numbers only. Positive and negative
variations of the sequence are never identified. -/
theorem somewhere_small {n C : ℕ} (hn : 0 < n) (a f : ℕ → ℕ)
    (h : ∀ i < n, f i + a (i+1) ≤ a i + C) :
    ∃ i < n, n * f i ≤ a 0 + n*C := by
  have hu : ∑ i ∈ range n, (f i + a (i+1)) ≤ ∑ i ∈ range n, (a i + C) :=
    sum_le_sum fun i hi => h i (mem_range.mp hi)
  have he : (∑ i ∈ range n, a (i+1)) + a 0 = ∑ i ∈ range n, a i + a n := by
    rw [← sum_range_succ',sum_range_succ]
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hu
  obtain ⟨i,hi,hle⟩ := exists_min_image (range n) f (nonempty_range_iff.mpr hn.ne')
  have hlo : ∑ _ ∈ range n, f i ≤ ∑ k ∈ range n, f k := sum_le_sum hle
  simp only [sum_const,card_range,smul_eq_mul] at hlo
  exact ⟨i,mem_range.mp hi,by omega⟩

/-- Looking at K consecutive pairs, spaced two apart, is sufficient. -/
theorem narrow_pair (hk : 0 < K) (I : ∀ i : ℕ, Fin (K+2*i) → Finset E)
    (B : ℕ → Finset E) (h : ∀ i ≤ K, Near G S η (I i) (B i)) :
    ∃ i < K, K * (B i \ (B i ∩ B (i+1))).card ≤ S.card + K*(3*K+1)*η := by
  have hd : ∀ i < K, (B i \ (B i ∩ B (i+1))).card + (B (i+1)).card ≤
      (B i).card + (3*K+1)*η := by
    intro i hi
    have he : K+2*(i+1) = K+2*i+2 := by omega
    obtain ⟨J,hJ⟩ : ∃ J : Fin (K+2*i+2) → Finset E, Near G S η J (B (i+1)) := by
      rw [← he]
      exact ⟨I _,h _ hi⟩
    have hl := (cut_reverse (h _ hi.le) hJ).trans
      (Nat.mul_le_mul_right η (show K+2*i+1 ≤ 3*K+1 by omega))
    have h₁ := card_sdiff_add_card_inter (B (i+1)) (B i)
    rw [inter_comm] at h₁
    have h₂ := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := B i) (s₂ := B (i+1)))
    omega
  obtain ⟨i,hi,hf⟩ := somewhere_small hk (fun i => (B i).card)
    (fun i => (B i \ (B i ∩ B (i+1))).card) hd
  rw [← mul_assoc] at hf
  exact ⟨i,hi,hf.trans (Nat.add_le_add_right (card_le_card (h _ (Nat.zero_le K)).subset) _)⟩

end Rank2.Large

