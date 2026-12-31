import Rank2.Large.Move
import Rank2.Large.Progress

/-! Rank guarantees for the moving quotient before and after a successful
trial and for its symbolic upper bound. The support can be imposed on the
displacement instead of changing matrix shapes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Transfer Finset

variable {K I T J : Type} [Field K] [Fintype I] [Fintype T]
  [DecidableEq I] [DecidableEq T]
  {C S U X : Matrix T T K} {L : Matrix I T K}
  {A B F Ω : Finset T} {E : Matrix F I K} {η b c q : ℕ}

def pick (L : Matrix I T K) (A : Finset T) := L.submatrix id ((↑) : A → T)

omit [Fintype T] [DecidableEq I] [DecidableEq T] in
theorem pick_mul (Y : Matrix J I K) (L : Matrix I T K) (A : Finset T) :
    pick (Y*L) A = Y * pick L A := by
  simpa only [pick,submatrix_id_id] using
    Matrix.submatrix_mul Y L id id ((↑) : A → T) Function.bijective_id

omit [Fintype T] in
theorem project_rank (he : E * pick L F = 1) (A : Finset T) :
    ((cols L).contract F).r A = ((1-pick L F*E) * pick L A).rank := by
  have h : cols ((1-pick L F*E)*L) = (cols L).contract F :=
    projection (Q := E) (show pick L F * E * pick L F = pick L F by
      rw [Matrix.mul_assoc,he,Matrix.mul_one])
  rw [← h,cols_r]
  exact congrArg Matrix.rank (pick_mul ..)

def corrected (C : Matrix T T K) (L : Matrix I T K) (F : Finset T) (E : Matrix F I K) :=
  C - pick C F * E * L

def secondTest (C : Matrix T T K) (L : Matrix I T K) (F A : Finset T)
    (E : Matrix F I K) (U : Matrix T T K) :=
  (1-pick L F*E)*L*U*(pick C A - pick C F*E*pick L A)

theorem moving_rank (he : E * pick L F = 1) (hs : Resolves C X S)
    (hu : Resolves (corrected C L F E) X U) (A : Finset T) :
    ((cols (moveL C S L)).contract F).r A =
     ((1-pick L F*E)*pick L A + secondTest C L F A E U).rank := by
  have hm (Z : Finset T) : pick (moveL C S L) Z = pick L Z + L*S*pick C Z := by
    rw [← pick_mul]
    rfl
  have hh : carried E L U (pick C F) * pick (moveL C S L) F = 1 := by
    rw [hm]
    exact travel_left he hs hu
  rw [project_rank hh,hm,hm]
  exact congrArg Matrix.rank (projection_moves he hs hu)

theorem second_gain (he : E * pick L F = 1) (hs : Resolves C X S)
    (hu : Resolves (corrected C L F E) X U)
    (h₀ : ((cols L).contract F).r A ≤ 2*η)
    (h : b ≤ (secondTest C L F A E U).rank) :
    b ≤ ((cols (moveL C S L)).contract F).r A + 2*η := by
  rw [moving_rank he hs hu]
  rw [project_rank he] at h₀
  let M := (1 - pick L F*E)*pick L A
  let T' := secondTest C L F A E U
  have h₁ := rank_sum_le (M + T') ((-1 : Matrix I I K)*M)
  have h₂ := rank_mul_le_right (-1 : Matrix I I K) M
  rw [Matrix.neg_mul,Matrix.one_mul,show M + T' + -M = T' by abel] at h₁
  exact h.trans (h₁.trans (Nat.add_le_add_left (by
    rw [Matrix.neg_mul,Matrix.one_mul] at h₂
    exact h₂.trans h₀) _))

theorem second_upper (he : E * pick L F = 1) (hs : Resolves C X S)
    (hu : Resolves (corrected C L F E) X U)
    (h₀ : ((cols L).contract F).r A ≤ 2*η)
    (h : (secondTest C L F A E U).rank ≤ q) :
    (cols (moveL C S L)).r A ≤ F.card + 2*η + q := by
  let G := cols (moveL C S L)
  have h₁ : (G.contract F).r A ≤ 2*η+q := by
    unfold G
    rw [moving_rank he hs hu]
    rw [project_rank he] at h₀
    exact (rank_sum_le ..).trans (Nat.add_le_add h₀ h)
  have h₂ := G.contract_add F A
  have h₃ := G.size F
  have h₄ : G.r A ≤ G.r (F ∪ A) := G.mono subset_union_right
  change G.r A ≤ _
  omega

variable [Fintype J]
  {H : Fin (c+2) → Finset T} {W : Fin (c+1) → Finset T} {D : Fin c → Finset T}

/-- One-round progress entirely in terms of the actual matrices. -/
theorem moved_earn {M : Matrix I J K} {Q : Matrix J I K} {r N : ℕ}
    (hp : Pieces (cols L) Ω A B η H W D)
    (hc : c+1 < N) (hη : 2*(N*((N+6)*η)) ≤ b)
    (hk : Kept (cols L) (cols (moveL C S L)) Ω N η)
    (hq : M*Q*M = M)
    {E : Matrix (first H W) I K}
    (hb : b ≤ M.rank ∨ ((∀ i, Pack (cols (moveL C S L)) Ω (config H W D i)) ∧
      E * pick L (first H W) = 1 ∧ Resolves C X S ∧
      Resolves (corrected C L (first H W) E) X U ∧
      b ≤ (secondTest C L (first H W) A E U).rank)) :
    reward (cols L) Ω N r + b ≤
    reward (cols (Compress.left M Q (moveL C S L))) Ω N (r+M.rank) := by
  apply round_earn hp hc hk (cols_after_pivot _ hq) hη
  rcases hb with hb|⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact .inl hb
  · exact .inr ⟨h₁,second_gain h₂ h₃ h₄ hp.projected_rank h₅⟩

end Rank2.Large

