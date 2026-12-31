import Rank2.Large.MovedRank

/-! Transfer rank gain, both denominator checks, and bounds for
reinstating restricted variables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Transfer Compress
variable {I J T S' K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {C X Y U V S : Matrix T T K} {L : Matrix I T K} {R : Matrix T J K}
  {P : Matrix J I K} {F : Matrix I J K}

theorem resolves_feedback {D : Matrix T T K} (hv : Resolves C X V)
    (hu : Resolves (C-D) X U) : Resolves (-D) V U := by
  have h₁ := resolve_diff hv hu
  have h₂ := resolve_diff hu (A := -D) (by simpa using hv)
  constructor
  · rw [Matrix.mul_neg,Matrix.neg_mul, ← h₁]
    abel
  · rw [← h₂]
    abel

theorem transfer_gain (hf : F*P*F = F) (hp : P*F*P = P)
    (hv : Resolves C X V) (hu : Resolves (C-R*P*L) X U) :
    (F+L*V*R).rank = F.rank + (left F P L * U * right F P R).rank :=
  gain hf hp (resolves_feedback hv hu)

/-- The rank of a response at a displaced point, including its old pivot. -/
theorem retained_gain (hs : Resolves C Y S)
    (hv : Resolves (advance C S) X V)
    (hu : Resolves (advance C S - moveR C S R*P*moveL C S L) X U)
    (hf : (L*S*R)*P*(L*S*R) = L*S*R) (hp : P*(L*S*R)*P = P) :
    let W := S + (V + S*C*V + V*C*S + S*C*V*C*S)
    Resolves C (Y+X) W ∧
      (L*W*R).rank = (L*S*R).rank +
        (left (L*S*R) P (moveL C S L) * U * right (L*S*R) P (moveR C S R)).rank := by
  exact ⟨hs.compose hv,by rw [move_transfer]; exact transfer_gain hf hp hv hu⟩

variable [DecidableEq T]

theorem resolvent_change (hx : Resolves C X U) (hy : Resolves C Y V) :
    U - V = (1 + V*C)*(X-Y)*(1 + C*U) := by
  have h₁ : X * (1 + C*U) = U := by
    rw [Matrix.mul_add,mul_one,← Matrix.mul_assoc,hx.left]
  have h₂ : (1 + V*C) * Y = V := by rw [Matrix.add_mul,one_mul,hy.right]
  rw [Matrix.mul_sub,Matrix.sub_mul,h₂,Matrix.mul_assoc,h₁,Matrix.add_mul,Matrix.mul_add,
    one_mul,mul_one,Matrix.mul_assoc]
  abel

omit [Fintype I] [Fintype J] in
theorem displacement_change (hx : Resolves C X U) (hy : Resolves C Y V)
    (L : Matrix I T K) (R : Matrix T J K) :
    L*U*R = L*V*R + moveL C V L*(X-Y)*(1+C*U)*R := by
  have h := congrArg (fun M => L*M*R) (resolvent_change hx hy)
  change L*(U-V)*R = L*((1+V*C)*(X-Y)*(1+C*U))*R at h
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc L _ (1+C*U),
    ← Matrix.mul_assoc L (1+V*C),Matrix.mul_add L 1,Matrix.mul_one,← Matrix.mul_assoc L V C] at h
  rw [sub_eq_iff_eq_add.mp h,add_comm]
  rfl

theorem on_rows_restrict {I J T K : Type} [Field K] [Fintype T]
    (A : Matrix I T K) {W : Matrix T J K} {D : Finset T}
    (h : ∀ i ∉ D, ∀ j, W i j = 0) :
    A*W = pick A D * W.submatrix ((↑) : D → T) id := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  exact Fintype.sum_of_injective _ (Subtype.val_injective (p := (· ∈ D))) _ _
    (fun e he => by
      have hne : e ∉ D := fun h => he ⟨⟨e,h⟩, rfl⟩
      rw [h e hne j,mul_zero])
    (fun _ => rfl)

theorem changed_rank {D : Finset T} (hx : Resolves C X U) (hy : Resolves C Y V)
    (hd : ∀ i ∉ D, ∀ j, X i j = Y i j)
    (L : Matrix I T K) (R : Matrix T J K) :
    (L*U*R).rank ≤ (L*V*R).rank + (cols (moveL C V L)).r D := by
  have he : ∀ i ∉ D, ∀ j, (X-Y) i j = 0 := by
    intro i hi j
    rw [Matrix.sub_apply,hd i hi j,sub_self]
  rw [displacement_change hx hy, on_rows_restrict (moveL C V L) he,cols_r]
  apply (rank_sum_le ..).trans
  apply Nat.add_le_add_left
  exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans (rank_mul_le_left ..))

theorem restriction_loss {D : Finset T} (hx : Resolves C X U) (hy : Resolves C Y V)
    (hd : ∀ i ∉ D, ∀ j, X i j = Y i j)
    (L : Matrix I T K) (R : Matrix T J K) :
    (L*U*R).rank ≤ (L*V*R).rank + D.card :=
  (changed_rank hx hy hd L R).trans (Nat.add_le_add_left ((cols _).size _) _)

/-- End of an outer round when both batch trials return their upper bounds. -/
theorem both_upper [DecidableEq I] {D F A : Finset T} {E : Matrix F I K}
    {q₁ q₂ η : ℕ} (hx : Resolves C X U) (hy : Resolves C Y V)
    (hd : ∀ i ∉ D, ∀ j, X i j = Y i j) (he : E * pick L F = 1)
    (hs : Resolves (corrected C L F E) Y S)
    (h₀ : ((cols L).contract F).r A ≤ 2*η)
    (h₁ : (L*V*R).rank ≤ q₁)
    (h₂ : (secondTest C L F A E S).rank ≤ q₂) :
    (L*U*R).rank ≤ q₁ + F.card + 2*η + q₂ + (D \ A).card := by
  have hc := changed_rank hx hy hd L R
  have h := second_upper he hy hs h₀ h₂
  have hu := (cols (moveL C V L)).cut_le D A
  have hm := (cols (moveL C V L)).mono
    (Finset.inter_subset_right (s₁ := D) (s₂ := A))
  omega

end Rank2.Large

