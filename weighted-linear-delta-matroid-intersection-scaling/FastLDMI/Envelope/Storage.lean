import FastLDMI.Envelope.Total

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Connecting the real bound to the same execution as the witness -/

open Numeric.Entry

set_option synthInstance.maxSize 1900
set_option maxHeartbeats 1200000

variable {K S : Type} [Field K] [DecidableEq K] {p : ℕ}
    {C : StorageOps m (labels n x y) K S} {E : ChartEngine m (labels n x y) K S}

/-- The observation contains the actual solution (including both
witnesses), or failure, and the elapsed count of that very run. -/
def Guaranteed (step : Reduction.Relation n x y K) (J : IntegerInput n x y K) (D ε : ℝ) : Prop :=
  (∃! z : LDMI.Result n x y × ℕ, Reduction.Exec step J z.1 z.2) ∧
    ∀ z t, Reduction.Exec step J z t →
      IntegerSpec J z ∧ (t:ℝ) ≤ budget D ε (LDMI.inputSize n x y) (maxWeight J)

/-- The physical storage obligations concern unweighted dimensions and a
single digit. Once supplied, all constants in the integer bound are
independent of the field, dimensions, entries, twists and weights. -/
theorem storage (s : C.Spec E p α b e q) (h : 0 < m) (small : k ≤ 256)
    (pos : 0 < k) (eq : E.n = k * dim n x y) (rate : Rate E.data.M E.Q p f)
    (a : Rates E.n E.data.M f α b e q u) (v : Profile u E.n r A δ) (gap : 2*δ < ε)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Guaranteed (runStorage C E h k small) J (constant r A δ ε) ε := by
  obtain ⟨t,z⟩ := from_storage s h small pos eq rate hj
  refine ⟨t,?_⟩
  intro i j x
  obtain ⟨o,l⟩ := z i j x
  exact ⟨o,(Nat.cast_le.mpr l).trans (standard a v gap pos small eq _)⟩

structure Backend (n x y : ℕ) (K : Type) where
  m : ℕ
  multiplier : ℕ
  state : Type
  height : 0 < m
  small : multiplier ≤ 256
  storage : StorageOps m (labels n x y) K state
  engine : ChartEngine m (labels n x y) K state

namespace Backend

def task (v : Backend n x y K) := runStorage v.storage v.engine v.height v.multiplier v.small

def Ready (v : Backend n x y K) (r : ℕ) (A δ : ℝ) : Prop :=
  ∃ p α b e q f u, v.storage.Spec v.engine p α b e q ∧ 0 < v.multiplier ∧
    v.engine.n = v.multiplier * dim n x y ∧ Rate v.engine.data.M v.engine.Q p f ∧
    Rates v.engine.n v.engine.data.M f α b e q u ∧ Profile u v.engine.n r A δ

theorem Ready.correct {v : Backend n x y K} (s : v.Ready r A δ)
    (gap : 2*δ < ε) {J : IntegerInput n x y K} (hj : IsSkew J) :
    Guaranteed v.task J (constant r A δ ε) ε := by
  obtain ⟨_,_,_,_,_,_,_,p,t,d,i,a,b⟩ := s
  exact Envelope.storage p v.height v.small t d i a b gap hj

end Backend

end
end FastLDMI.Envelope
