import Rank2.Forest.Station
import Rank2.Forest.Violation
import Rank2.Reach.Shift

/-!
# At a stationary restriction, the sparse test matrix is exact
Both directions apply to arbitrary row sets, including transposed
instances used for the other endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Station
open Internal Transfer Pencil

variable {m p : ℕ} {K I : Type} [Field K] {Y : Memory m p} {C : Mid m K}
    {R : EntryTable m p K} {v : Probe p K} {L : Matrix I (Line m) K}

theorem Fixed.forward (h : Fixed Y C R v) (hz : L * Y.forest.Q C (R*v) = 0) :
    Reach.Silent L C R := by
  classical
  have hp : Y.forest.Passed L C (R*v) 0 (fun _ => True) :=
    ⟨hz,h.second,fun i _ => h.third i,fun i _ => h.inner i⟩
  have hc := (h.valid.certificate hp).rank_le
  have hb : count Y.forest.blocked = 0 := by simp [count,h.blocked]
  rw [hb] at hc
  simp only [Fintype.card_subtype,not_true_eq_false,Finset.filter_false,Finset.card_empty,
    mul_zero,add_zero,Nat.le_zero,rank_zero_iff] at hc
  rw [Reach.generic_zero] at hc
  exact hc

theorem Fixed.backward (h : Fixed Y C R v) (hz : Reach.Silent L C R) :
    L * Y.forest.Q C (R*v) = 0 := by
  have ht (i : I) (u : Probe p K) :
      Vanishes (pickRow L i) C (R*u) (Support.all m) 0 := by
    rw [Vanishes,Reach.generic_zero,Matrix.map_mul,← Matrix.mul_assoc]
    have he : (pickRow L i).map (liftHom m K) *
        res (C.map (liftHom m K)) (scales (generic (Support.all m) K)) *
        R.map (liftHom m K) = 0 := by
      ext ⟨⟩ j
      exact congrArg (fun M => M i j) hz
    rw [he,Matrix.zero_mul]
  have he (i : I) : pickRow L i * Y.forest.Q C (R*v) = 0 := by
    by_contra hh
    obtain ⟨j,k,_,_,u,hbad⟩ := h.valid.extract 0 _ hh
    exact hbad ((ht i u).mono (fun _ => Bool.le_true _) _)
  ext i j
  have hp := he i
  rw [← pickRow_mul] at hp
  exact congrArg (fun M : Left m K => M () j) hp

theorem Fixed.test (h : Fixed Y C R v) : Reach.TestMatrix C R (Y.forest.Q C (R*v)) :=
  fun _ _ => ⟨h.forward,h.backward⟩

end Rank2.Forest.Station
