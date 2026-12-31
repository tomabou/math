import Rank2.Forest.Deflate

/-! A single rank-one correction costs at most one held-column
replacement and two real-column insertions. This applies as well when
there are no rows or no columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] {L L' L'' : Labels I J}
    {M : Matrix I J K} {F G H : Data I J K} {t s : ℕ}
    {w : Matrix I Unit K} {u : Matrix Unit J K}

def Changes (L L' : Labels I J) (t : ℕ) :=
  ∃ S : Finset I, S.card ≤ t ∧ ∀ i, i ∉ S → L i = L' i

omit [Fintype I] [DecidableEq I] [Field K] in
theorem Changes.refl (L : Labels I J) (t : ℕ) : Changes L L t :=
  ⟨∅,Nat.zero_le _,fun _ _ => rfl⟩

omit [Fintype I] [Field K] in
theorem Changes.update (L : Labels I J) (i : I) (j : J ⊕ I) :
    Changes L (Function.update L i j) 1 :=
  ⟨{i},by simp,fun _ hn => (Function.update_of_ne (by simpa using hn) _ _).symm⟩

omit [Fintype I] [Field K] in
theorem Changes.trans (h : Changes L L' t) (h' : Changes L' L'' s) : Changes L L'' (t+s) := by
  obtain ⟨A,ha,he⟩ := h
  obtain ⟨B,hb,hf⟩ := h'
  exact ⟨A ∪ B,(Finset.card_union_le ..).trans (Nat.add_le_add ha hb),
    fun i hn => (he i (fun e => hn (Finset.mem_union_left _ e))).trans
       (hf i (fun e => hn (Finset.mem_union_right _ e)))⟩
inductive First (M : Matrix I J K) (F : Data I J K)
    (w : Matrix I Unit K) (u : Matrix Unit J K) : Data I J K → Prop where
  | rank : divisor (F.left*w) (induced F.labels u) ≠ 0 →
      First M F w u (rankOne F w u)
  | drop (i c : I) : divisor (F.left*w) (induced F.labels u) = 0 →
      induced F.labels u () i * (F.left*w) i () ≠ 0 →
      (held F w u i).left i c ≠ 0 → First M F w u (deflate M F w u i c)

theorem Valid.first (h : Valid M F) (w : Matrix I Unit K) (u : Matrix Unit J K) :
    ∃ G, First M F w u G := by
  by_cases hn : divisor (F.left*w) (induced F.labels u) = 0
  · obtain ⟨i,hi⟩ := divisor_failure hn
    obtain ⟨c,hc⟩ := replacement_exists (h.middle (restored hn hi)).1 i
    exact ⟨_,.drop i c hn hi hc⟩
  · exact ⟨_,.rank hn⟩

theorem First.valid (h : First M F w u G) (hv : Valid M F) :
    Valid (M+w*u) G := by
  cases h with
  | rank hn => exact hv.rankOne hn
  | drop i c hn hi hc => exact hv.deflate (restored hn hi) hc

theorem First.count_bound (h : First M F w u G) :
    count F.labels ≤ count G.labels + 1 := by
  cases h with
  | rank => exact Nat.le_succ _
  | drop i c hn hi hc =>
    have he := count_update F.labels i (.inr c)
    rw [real_of_term hi,Sum.isLeft_inr] at he
    simp only [↓reduceIte, Bool.false_eq_true] at he
    exact (Nat.le_add_right _ 0).trans he.ge
theorem First.changed (h : First M F w u G) : Changes F.labels G.labels 1 := by
  cases h with
  | rank => exact .refl _ _
  | drop i c => exact .update _ i (.inr c)

inductive Repairs (M : Matrix I J K) : ℕ → Data I J K → Data I J K → Prop where
  | done {F : Data I J K} (t) : Full F → Repairs M t F F
  | next {F G : Data I J K} {t : ℕ} (i : I) (j : J) :
      Candidate F i j → Repairs M t (exchange M F i (.inl j)) G → Repairs M (t+1) F G

theorem Repairs.valid (h : Repairs M t F G) (hv : Valid M F) : Valid M G ∧ Full G := by
  induction h with
  | done _ hf => exact ⟨hv,hf⟩
  | next i j hi _ ih => exact ih (hv.insert hi.2)

theorem Repairs.changed (h : Repairs M t F G) : Changes F.labels G.labels t := by
  induction h with
  | done => exact .refl _ _
  | next i j hi _ ih =>
    rw [Nat.add_comm]
    exact (Changes.update _ i (.inl j)).trans ih

variable [Fintype J]

theorem Valid.full (h : Valid M F) (he : M.rank ≤ count F.labels) : Full F := by
  by_contra hn
  obtain ⟨i,j,hij⟩ := can_insert hn
  have hh := (h.insert hij.2).lower
  rw [improved hij] at hh
  omega
theorem repair_exists (h : Valid M F) (he : M.rank ≤ count F.labels + t) :
    ∃ G, Repairs M t F G := by
  induction t generalizing F with
  | zero => exact ⟨_,.done 0 (h.full he)⟩
  | succ t ih =>
    by_cases hf : Full F
    · exact ⟨_,.done _ hf⟩
    obtain ⟨i,j,hij⟩ := can_insert hf
    have hm : M.rank ≤ count (exchange M F i (.inl j)).labels + t := by
      rw [improved hij]
      omega
    obtain ⟨G,hg⟩ := ih (h.insert hij.2) hm
    exact ⟨_,.next i j hij hg⟩

theorem repair_two (h : Valid M F) (hf : Full F) (hg : First M F w u G) :
    ∃ H, Repairs (M+w*u) 2 G H := by
  apply repair_exists (hg.valid h)
  have he := hf.upper h w u
  have hh := hg.count_bound
  omega

theorem update (h : Valid M F) (hf : Full F) (w : Matrix I Unit K) (u : Matrix Unit J K) :
    ∃ G H, First M F w u G ∧ Repairs (M+w*u) 2 G H ∧
      Valid (M+w*u) H ∧ Full H ∧ Changes F.labels H.labels 3 := by
  obtain ⟨G,hg⟩ := h.first w u
  obtain ⟨H,hh⟩ := repair_two h hf hg
  obtain ⟨hv,hm⟩ := hh.valid (hg.valid h)
  exact ⟨G,H,hg,hh,hv,hm,hg.changed.trans hh.changed⟩

end Rank2.Forest.Frame
