import Rank2.Large.Score

/-! The progress lemma for a fixed colour scale. All inequalities have been
cleared of denominators. A round either increases the rank or increases one
of the near-optimal packing sizes prior to completing the new pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Finset
variable {E : Type} [DecidableEq E] [Fintype E] {G G' G'' : Ground E}
  {S A B : Finset E} {C r r' s b η m j c : ℕ}

def mass (C : ℕ) := ∑ i ∈ range C, i

def score (G : Ground E) (S : Finset E) (C r : ℕ) :=
  (mass C+1)*r + ∑ i ∈ range C, cap G S i

theorem score_le (G : Ground E) (hs : S.card ≤ 2*m) (hr : r ≤ 8*m) (hc : 1 ≤ C) :
    score G S C r ≤ 18*C*C*m := by
  have hc' : 1 ≤ C*C := Nat.mul_pos hc hc
  have hm : mass C ≤ C*C := by
    have he : ∑ i ∈ range C, i ≤ ∑ _ ∈ range C, C :=
      sum_le_sum fun i hi => (mem_range.mp hi).le
    simpa [mass] using he
  have h₁ : (mass C+1)*r ≤ (2*(C*C))*(8*m) := Nat.mul_le_mul (by omega) hr
  have h₂ : ∑ i ∈ range C, cap G S i ≤ (C*C)*(2*m) := calc
    _ ≤ ∑ _ ∈ range C, 2*m := sum_le_sum fun i _ => (cap_size G S i).trans hs
    _ = C*(2*m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  unfold score
  exact (Nat.add_le_add h₁ h₂).trans (by ring_nf; exact le_rfl)

theorem score_pivot (h : ∀ U, G'.r U ≤ G''.r U + s) :
    score G' S C r + s ≤ score G'' S C (r+s) := by
  have hl : ∑ i ∈ range C, cap G' S i ≤ ∑ i ∈ range C, (cap G'' S i + i*s) :=
    sum_le_sum fun i _ => cap_after_loss h _ _
  rw [sum_add_distrib,← sum_mul] at hl
  unfold score mass
  rw [Nat.mul_add, Nat.add_mul _ _ s, one_mul]
  omega

/-- Preservation of the selected primal solutions is sufficient. -/
def Kept (G G' : Ground E) (S : Finset E) (C η : ℕ) : Prop :=
  ∀ i < C, cap G S i ≤ cap G' S i + η

theorem Kept.of_near {I : ∀ i : ℕ, Fin i → Finset E} {T : ℕ → Finset E}
    (h : ∀ i < C, Near G S η (I i) (T i))
    (k : ∀ i < C, Pack G' S (I i)) : Kept G G' S C η :=
  fun i hi => (h i hi).keep (k i hi)

theorem Kept.score (h : Kept G G' S C η) (r : ℕ) :
    Large.score G S C r ≤ Large.score G' S C r + C*η := by
  have hl : ∑ i ∈ range C, cap G S i ≤ ∑ i ∈ range C, (cap G' S i + η) :=
    sum_le_sum fun i hi => h _ (mem_range.mp hi)
  rw [sum_add_distrib,sum_const,card_range, smul_eq_mul] at hl
  exact by unfold Large.score; omega

theorem Kept.extra (h : Kept G G' S C η) (r : ℕ) (hj : j < C) :
    Large.score G S C r + cap G' S j ≤ Large.score G' S C r + cap G S j + C*η := by
  let e := (range C).erase j
  have hl : ∑ i ∈ e, cap G S i ≤ ∑ i ∈ e, (cap G' S i + η) :=
    sum_le_sum fun i hi => h _ (mem_range.mp (mem_of_mem_erase hi))
  have he : e.card ≤ C := (card_le_card (erase_subset ..)).trans (card_range _).le
  have hu := Nat.mul_le_mul_right η he
  rw [sum_add_distrib,sum_const, smul_eq_mul] at hl
  have h₁ : ∑ i ∈ e, cap G S i + cap G S j = ∑ i ∈ range C, cap G S i :=
    sum_erase_add _ _ (mem_range.mpr hj)
  have h₂ : ∑ i ∈ e, cap G' S i + cap G' S j = ∑ i ∈ range C, cap G' S i :=
    sum_erase_add _ _ (mem_range.mpr hj)
  unfold Large.score
  omega

theorem scaled {x y q : ℕ} (hj : 0 < j) (hc : j ≤ C)
    (hp : j*x + b ≤ j*(y+q)) : C*x + b ≤ C*(y+q) := by
  have hxy : x ≤ y+q := Nat.le_of_mul_le_mul_left ((Nat.le_add_right ..).trans hp) hj
  have hu := Nat.mul_le_mul_left (C-j) hxy
  rw [Nat.sub_mul, Nat.sub_mul] at hu
  have := Nat.mul_le_mul_right x hc
  have := Nat.mul_le_mul_right (y+q) hc
  omega

theorem rank_progress (hk : Kept G G' S C η) (hl : ∀ U, G'.r U ≤ G''.r U + s)
    (hC : 0 < C) (hs : b ≤ s) (r : ℕ) :
    C*score G S C r + b ≤ C*(score G'' S C (r+s) + (C+6)*η) := by
  have hp := score_pivot (S := S) (C := C) (r := r) hl
  have hg := hk.score r
  apply scaled (j := 1) (by decide) hC
  rw [one_mul,one_mul,Nat.add_mul]
  omega

theorem colour_progress (hk : Kept G G' S C η) (hl : ∀ U, G'.r U ≤ G''.r U + s)
    (hj : 0 < j) (hc : j < C)
    (hb : j*cap G S j + b ≤ j*(cap G' S j + 4*η) + 2*η) (r : ℕ) :
    C*score G S C r + b ≤ C*(score G'' S C (r+s) + (C+6)*η) := by
  have hp := score_pivot (S := S) (C := C) (r := r) hl
  have hg := hk.extra r hc
  have he := Nat.mul_le_mul_left j hg
  have hu := Nat.mul_le_mul_left j hp
  have hm := Nat.le_mul_of_pos_left (2*η) hj
  apply scaled hj hc.le
  rw [Nat.add_mul]
  simp only [Nat.mul_add] at hb he hu ⊢
  have hw : j * (6*η) = j * (4*η) + j * (2*η) := by ring
  omega

def reward (G : Ground E) (S : Finset E) (C r : ℕ) := 2*(C*score G S C r)

theorem earn (h : C*score G S C r + b ≤ C*(score G'' S C r' + (C+6)*η))
    (he : 2*(C*((C+6)*η)) ≤ b) : reward G S C r + b ≤ reward G'' S C r' := by
  rw [Nat.mul_add] at h
  unfold reward
  omega

theorem round_earn {H : Fin (c+2) → Finset E} {T : Fin (c+1) → Finset E}
    {D : Fin c → Finset E}
    (hp : Pieces G S A B η H T D) (hc : c+1 < C)
    (hk : Kept G G' S C η) (hl : ∀ U, G'.r U ≤ G''.r U + s)
    (he : 2*(C*((C+6)*η)) ≤ b)
    (hb : b ≤ s ∨ ((∀ i, Pack G' S (config H T D i)) ∧
      b ≤ (G'.contract (first H T)).r A + 2*η)) (r : ℕ) :
    reward G S C r + b ≤ reward G'' S C (r+s) := by
  apply earn _ he
  rcases hb with h|⟨h,hb⟩
  · exact rank_progress hk hl (by omega) h _
  · exact colour_progress hk hl (Nat.succ_pos _) hc (hp.gain h hb) _

theorem round_limit (G : ℕ → Ground E) (r : ℕ → ℕ) (C b n : ℕ)
    (hC : 0 < C) (hs : S.card ≤ 2*m) (hr : r n ≤ 8*m)
    (h : ∀ i < n, reward (G i) S C (r i) + b ≤ reward (G (i+1)) S C (r (i+1))) :
    n*b ≤ 36*C*C*C*m := by
  have hlo : n*b ≤ reward (G n) S C (r n) := by
    clear hr
    induction n with
    | zero => simp
    | succ n ih =>
      have hx := ih (fun i hi => h _ (by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right hx _).trans (h _ (by omega))
  apply hlo.trans
  have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (score_le (G n) hs hr hC))
  unfold reward
  exact hm.trans (by ring_nf; exact le_rfl)

end Rank2.Large

