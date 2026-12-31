import Rank2.RankSplit

/-! Pointwise rank compression to twice the inner width. We use row and
column generators from two selected inverses. Both reduced arrays have the
full inner width, so no dynamic change of array shape is required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {I J T U V K : Type} [Field K] [Fintype I] [Fintype J]
    [Fintype T] [Fintype U] [Fintype V]

omit [Fintype I] [Fintype U] in
theorem swap_rank (A : Matrix I J K) (B : Matrix I V K) (C : Matrix U J K) (D : Matrix U V K) :
    (fromBlocks A B C D).rank = (fromBlocks D C B A).rank := by
  have h : (fromBlocks A B C D).submatrix (Equiv.sumComm U I) (Equiv.sumComm V J) =
      fromBlocks D C B A := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [← h,Matrix.rank_submatrix]

omit [Fintype U] in
theorem zero_corner_le (A : Matrix I T K) (B : Matrix T J K) (C : Matrix T T K)
    (P : Matrix U I K) (Q : Matrix J V K) :
    (fromBlocks 0 (P*A) (B*Q) C).rank ≤ (fromBlocks 0 A B C).rank := by
  classical
  let L := fromBlocks P (0 : Matrix U T K) (0 : Matrix T I K) (1 : Matrix T T K)
  let R := fromBlocks Q (0 : Matrix J T K) (0 : Matrix T V K) (1 : Matrix T T K)
  have he : fromBlocks 0 (P*A) (B*Q) C = L * fromBlocks 0 A B C * R := by
    simp [L,R,Matrix.fromBlocks_multiply]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem zero_corner_eq {L : Matrix I T K} {R : Matrix T J K}
    {P : Matrix T I K} {Q : Matrix J T K} (hl : L*P*L = L) (hr : R*Q*R = R)
    (C X : Matrix T T K) :
    (fromBlocks 0 (L*X) (-R) C).rank = (fromBlocks 0 (P*L*X) (-(R*Q)) C).rank := by
  refine Nat.le_antisymm ?_ ?_
  · have h := zero_corner_le (P*L*X) (-(R*Q)) C L R
    rw [← Matrix.mul_assoc L, ← Matrix.mul_assoc L, hl, Matrix.neg_mul, hr] at h
    exact h
  · rw [Matrix.mul_assoc P, ← Matrix.neg_mul]
    exact zero_corner_le _ _ _ _ _

variable [DecidableEq T]

theorem identity_schur (A : Matrix I J K) (B : Matrix I T K) (C : Matrix T J K) :
    (fromBlocks A B (-C) 1).rank = Fintype.card T + (A+B*C).rank := by
  rw [swap_rank]
  have h := block_residual (A := (1 : Matrix T T K)) (P := 1) (-C) B A
    (by simp) (by simp)
  rw [h]
  simp only [rank_one,Matrix.one_mul,Matrix.mul_one,sub_self,Matrix.mul_neg,sub_neg_eq_add]
  rw [swap_rank,block_rank_zero]

namespace Compress

def left (A : Matrix I J K) (P : Matrix J I K) (U : Matrix I T K) :=
  U - A*(P*U)

def right (A : Matrix I J K) (P : Matrix J I K) (V : Matrix T J K) :=
  V - V*P*A

structure Core (T K : Type) where
  D : Matrix T T K
  E : Matrix T T K
  Z : Matrix T T K

def core (P : Matrix J I K) (U : Matrix I T K) (V : Matrix T J K)
    (L : Matrix I T K) (R : Matrix T J K) (Q : Matrix T I K) (W : Matrix J T K) :
    Core T K := ⟨Q*L,R*W,V*(P*U)⟩

def Core.value (B : Core T K) (X : Matrix T T K) : Matrix (T ⊕ T) (T ⊕ T) K :=
  fromBlocks 0 (B.D * X) (-B.E) (1 + B.Z * X)

def Represents (A : Matrix I J K) (U : Matrix I T K) (V : Matrix T J K)
    (r : ℕ) (B : Core T K) : Prop :=
  ∀ X : Matrix T T K, Fintype.card T + (A + U*X*V).rank = r + (B.value X).rank

theorem compress {A : Matrix I J K} {P : Matrix J I K} {U : Matrix I T K} {V : Matrix T J K}
    {Q : Matrix T I K} {W : Matrix J T K} {r l z : ℕ}
    (ha : Elim.Pivot A r P) (hl : Elim.Pivot (left A P U) l Q)
    (hr : Elim.Pivot (right A P V) z W) :
    Represents A U V r (core P U V (left A P U) (right A P V) Q W) := by
  intro X
  rw [← identity_schur,block_residual _ _ _ ha.exact ha.reflexive, ha.rank]
  have he : U*X - A*P*(U*X) = left A P U * X := by
    simp [left, Matrix.sub_mul,Matrix.mul_assoc]
  have he' : -V - (-V)*P*A = -right A P V := by
    rw [right,Matrix.neg_mul,Matrix.neg_mul,neg_sub_neg,neg_sub]
  have hz : 1 - (-V)*P*(U*X) = 1 + V*(P*U)*X := by
    simp [Matrix.mul_assoc]
  rw [he,he',hz,zero_corner_eq hl.exact hr.exact]
  rfl

end Compress
end Rank2

namespace Rank2
variable {I J T K L : Type} [Field K] [Field L] [Fintype I] [Fintype J]
    [Fintype T] [DecidableEq T]

theorem Elim.Pivot.map {A : Matrix I J K} {P : Matrix J I K} {r : ℕ}
    (h : Elim.Pivot A r P) (f : K →+* L) : Elim.Pivot (A.map f) r (P.map f) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i,j,fun x hx y => by simp [h.offRow x hx],fun x hx y => by simp [h.offCol x hx],
    ?_,?_⟩
  · rw [← Matrix.map_mul,Matrix.submatrix_map,h.onRows,Matrix.map_one _ (map_zero f) (map_one f)]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, h.exact]

namespace Compress

def Core.map (B : Core T K) (f : K →+* L) : Core T L :=
  ⟨B.D.map f,B.E.map f,B.Z.map f⟩

def Universal (A : Matrix I J K) (U : Matrix I T K) (V : Matrix T J K)
    (r : ℕ) (B : Core T K) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L), Represents (A.map f) (U.map f) (V.map f) r (B.map f)

theorem universal {A : Matrix I J K} {P : Matrix J I K} {U : Matrix I T K} {V : Matrix T J K}
    {Q : Matrix T I K} {W : Matrix J T K} {r l z : ℕ}
    (ha : Elim.Pivot A r P) (hl : Elim.Pivot (left A P U) l Q)
    (hr : Elim.Pivot (right A P V) z W) :
    Universal A U V r (core P U V (left A P U) (right A P V) Q W) := by
  intro L _ f
  have hL := hl.map f
  have hR := hr.map f
  simp only [left,right,Matrix.map_sub f (map_sub f),Matrix.map_mul] at hL hR
  have he := compress (U := U.map f) (V := V.map f) (ha.map f) hL hR
  simpa only [core, Core.map, left, right, Matrix.map_sub f (map_sub f), Matrix.map_mul] using he

end Compress
end Rank2
