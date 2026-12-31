import Rank2.PivotLocal.Footprint
import Rank2.Local.Contract

/-! Semantic pivot invariant. The selected inverse moves mathematically. The program retains only its three induced transfer matrices. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}
  {D : Instance m I J K} {W : Finset (Line m)} {Y : Finset I} {Z : Finset J}
  {x y : Fin m → K} {v₀ : Data n p m K} {z : Fin d → K}

open Elim Compress Large.Batch

abbrev Scene (n p m : ℕ) (K : Type) := Instance m (Fin n) (Fin p) K

def State (v₀ : Data n p m K) (t : Fin m → K) (D : Scene n p m K) :=
  ∃ e P, Pivot (atPoint v₀ (Support.all m) t) e P ∧
    D = baseInstance v₀ (Support.all m) t P

variable {D' : Scene n p m K} {t₀ : Fin m → K}

def progress (D : Instance m I J K) (x : Fin m → K) :=
  regular D.C (scales x) ∧ D.value x ≠ 0

def score (v₀ : Data n p m K) (t : Fin m → K) := numeric v₀ (Support.all m) t

omit [DecidableEq K] in
theorem State.pass (h : State v₀ t₀ D') (hl : response D'.L D'.C D'.R univ * k^2 ≤ 100*m) :
    (Pencil.rank v₀ (Support.all m) - score v₀ t₀) * k^2 ≤ 100*m := by
  obtain ⟨e,P,hP,rfl⟩ := h
  rw [gap_formula hP,score,numeric,hP.rank,Nat.add_sub_cancel_left]
  have hv := displaced_rank (baseInstance v₀ (Support.all m) t₀ P) univ t₀
  have hs : boolSet (univ : Finset (Fin m)) = Support.all m := by
    ext; simp [boolSet,Support.all]
  rw [hs] at hv
  exact (Nat.mul_le_mul_right (k^2) hv).trans hl

omit [DecidableEq K] in
theorem State.step {a : ℕ} {Q : Matrix (Fin p) (Fin n) K}
    (h : State v₀ t₀ D') (hw : progress D' x)
    (hq : Pivot (D'.value x) a Q) :
    State v₀ (t₀+x) (current D' x Q) ∧ score v₀ t₀ < score v₀ (t₀+x) := by
  obtain ⟨e,P,hP,rfl⟩ := h
  let D := baseInstance v₀ (Support.all m) t₀ P
  let A := atPoint v₀ (Support.all m) t₀
  let U := Pencil.u v₀
  let V := v v₀
  let S := D.movement x
  let P₀ := keep P U V S
  let A' := shift A U (scales x) V
  have he : atPoint v₀ (Support.all m) (t₀+x) = A' :=
    at_shift v₀ (fun i hi => False.elim (hi ((active_iff ..).mpr rfl))) rfl
  have hs : Resolves (feedback P U V) (scales x) S := of_regular hw.1
  have hp' : Pivot A' (e+a) (finish A' P₀ Q) := pivot_update hP hs hq
  have hm : Transfer.residual A' P₀ = D.value x := by
    have hz : Transfer.residual A P = 0 := sub_eq_zero.mpr hP.exact.symm
    unfold A' P₀
    rw [shift_residual A hs,hz,zero_add]
    rfl
  constructor
  · refine ⟨e+a,finish A' P₀ Q,by rw [he]; exact hp',?_⟩
    unfold baseInstance
    rw [he]
    dsimp only
    rw [left_finish,feedback_finish,right_finish,hm]
    have hl : left A' P₀ U = moveL D.C S D.L := left_after _ hs
    have hr : right A' P₀ V = moveR D.C S D.R := right_after _ hs
    have hc : feedback P₀ U V = advance D.C S := feedback_after ..
    change current D x Q =
      Instance.mk (left A' P₀ U-D.value x*Q*left A' P₀ U)
        (feedback P₀ U V-right A' P₀ V*Q*left A' P₀ U)
        (right A' P₀ V-right A' P₀ V*Q*D.value x)
    rw [hl,hr,hc]
    rfl
  · unfold score numeric
    rw [he,hp'.rank,hP.rank]
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (fun hh =>
      hw.2 ((rank_zero_iff _).mp (hq.rank.trans hh))))

end Rank2.PivotLocal
