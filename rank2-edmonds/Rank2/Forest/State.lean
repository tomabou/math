import Rank2.Forest.Restrict
import Rank2.MovePivot
import Rank2.Internal.Displacement

/-! Masked numerical transfer tables throughout a phase. The selected
pivot recording their semantic origin need not be updated at run time. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Pencil Transfer Internal

variable {m n p r : ℕ} {K : Type} [Field K] {s : Support m} {t x : Fin m → K}
    {a : Data n p m K} {L : Matrix (Fin n) (Line m) K}
    {R : Matrix (Line m) (Fin p) K} {C S : Mid m K}

def State (a : Data n p m K) (s : Support m) (t : Fin m → K) (r : ℕ)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : Matrix (Line m) (Fin p) K) : Prop :=
  ∃ P : Matrix (Fin p) (Fin n) K, Elim.Pivot (atPoint a s t) r P ∧
    L = Compress.left (atPoint a s t) P (u a) ∧
    C = mask s K * feedback P (u a) (v a) ∧
    R = mask s K * Compress.right (atPoint a s t) P (v a)

theorem State.numeric (h : State a s t r L C R) : Pencil.numeric a s t = r := by
  obtain ⟨_,hp,_⟩ := h
  exact hp.rank

theorem scale_mask (s : Support m) (x : Fin m → K) :
    scales x * mask s K = scales (masked s x) := by
  ext i j
  rw [mul_mask]
  by_cases he : i = j
  · subst j
    simp [scales,masked]
  · simp [scales,he]

theorem masked_add (s : Support m) (t x : Fin m → K) :
    masked s (t+x) = masked s t + masked s x := by
  funext i
  cases hs : s i <;> simp [masked,hs]

theorem shift_point (a : Data n p m K) (s : Support m) (t x : Fin m → K) :
    atPoint a s (t+x) = shift (atPoint a s t) (u a) (scales x * mask s K) (v a) := by
  rw [shift,atPoint_formula,atPoint_formula,scale_mask,masked_add,scales_add,
    Matrix.mul_add,Matrix.add_mul,add_assoc]

theorem State.rank_change (h : State a s t r L C R) (hs : Resolves C (scales x) S) :
    Pencil.numeric a s (t+x) = r + (L*S*R).rank := by
  obtain ⟨P,hp,rfl,rfl,rfl⟩ := h
  rw [Pencil.numeric,shift_point,gain hp.exact hp.reflexive (restrict_resolves hs),hp.rank]
  simp only [Matrix.mul_assoc]

theorem State.increase (h : State a s t r L C R) (hs : Resolves C (scales x) S)
    (he : L*S*R ≠ 0) : r < Pencil.numeric a s (t+x) := by
  rw [h.rank_change hs]
  have hn := mt (rank_zero_iff _).mp he
  omega

theorem State.advance (h : State a s t r L C R) (hs : Resolves C (scales x) S)
    (he : L*S*R = 0) :
    State a s (t+x) r (moveL C S L) (Transfer.advance C S) (moveR C S R) := by
  obtain ⟨P,hp,rfl,rfl,rfl⟩ := h
  have hu := restrict_resolves hs
  have hr := shift_residual (atPoint a s t) hu
  rw [show Transfer.residual (atPoint a s t) P = 0 by rw [Transfer.residual,hp.exact,sub_self],
    zero_add] at hr
  simp only [Matrix.mul_assoc] at he hr
  rw [he] at hr
  have eq := sub_eq_zero.mp hr
  rw [State,shift_point]
  refine ⟨keep P (u a) (v a) (S * mask s K),?_,?_,?_,?_⟩
  · obtain ⟨f,g,hpin⟩ := hp
    have moved := ((selected hpin).move hu).pinned
    rw [← eq] at moved
    exact ⟨f,g,moved⟩
  · rw [left_after _ hu]
    simp only [moveL,Matrix.mul_assoc]
  · rw [feedback_after]
    simp only [Transfer.advance,Matrix.mul_add,Matrix.mul_assoc]
  · rw [right_after _ hu]
    simp only [moveR,Matrix.mul_add,Matrix.mul_assoc]

end Rank2.Forest
