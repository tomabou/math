import Rank2.Internal.Compress
import Rank2.Internal.FlatSpeed
import Rank2.Internal.Decision

/-! A single contract for the decision and witness variants of the
atomic problem. In the decision variant a nonzero result certifies
nonvanishing without imposing any condition on the point vector. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Bundle

abbrev Raw (d m : ℕ) := Both (Point d) (Instance m)
abbrev Prediction (m : ℕ) := Both Flag (Point m)
abbrev Atom (d m : ℕ) := Code (Raw d m) (Prediction m)

variable {K : Type} [Field K] {m d h k : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {need s : Bool} {v : Fin m → K}
    {L : Set (Fin m)} {σ : Fin k → Fin m} {u : Fin k → K}

def Verdict (need : Bool) (a : Left m K) (C : Mid m K) (b : Right m K)
    (V : Prop) (s : Bool) (v : Fin m → K) : Prop :=
  (s = false ∧ V) ∨ (s = true ∧ ¬V ∧ (need = true → Witness a C b v))

def RightAnswer (need : Bool) (a : Left m K) (C : Mid m K) (b : Right m K)
    (y : Prediction m K) :=
  Verdict need a C b (Vanishes a C b (Support.all m) 0) y.1 y.2

theorem above (hw : Witness a C b v) : ¬ Vanishes a C b (Support.all m) 0 :=
  hw.not_vanishes (by simp [Supported,Support.all]) 0

theorem of_witness (hw : WitnessResult a C b s v) (need : Bool) :
    RightAnswer need a C b (s,v) := by
  rcases hw with h|⟨rfl,hw⟩
  · exact .inl h
  · exact .inr ⟨rfl,above hw,fun _ => hw⟩

theorem RightAnswer.witness (h : RightAnswer true a C b (s,v)) :
    WitnessResult a C b s v := by
  rcases h with h|⟨hs,_,hw⟩
  · exact .inl h
  · exact .inr ⟨hs,hw rfl⟩

theorem RightAnswer.decision (h : RightAnswer need a C b (s,v)) :
    s = false ↔ Vanishes a C b (Support.all m) 0 := by
  change Verdict _ _ _ _ _ s v at h
  unfold Verdict at h
  rcases h with ⟨rfl,h⟩|⟨rfl,h,_⟩ <;> simp [h]

theorem Slots.transfer (h : Slots L σ) (hn : L.Nonempty)
    (hz : Function.Injective z) (hd : 5 < d)
    (hv : RightAnswer need (subL σ a) (subB σ C) (subR σ b) (s,u)) :
    Verdict need a C b (Vacant a C b L) s (extend σ u) := by
  have he := h.vacant (a := a) (C := C) (b := b) hn hz hd
  rcases hv with ⟨hs,hv⟩|⟨hs,hv,hw⟩
  · exact .inl ⟨hs,he.mpr hv⟩
  · exact .inr ⟨hs,he.not.mpr hv,fun h' => (witness_iff σ u).mpr (hw h')⟩

def AtomCorrect (need : Bool) (q : Atom d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K),
    Stage.Alphabet g h z → 2 ≤ h → Small g h a → Small g h C → Small g h b →
    ∀ (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m)),
    0 < m → Atomic (system hl ha) Set.univ → Linked (system hl ha) Set.univ →
    Yields g q (z,a,C,b) (RightAnswer need a C b) w (P.eval (h+d+m))

def AtomSpeed (need : Bool) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Atom d m) (w : ℕ),
      AtomCorrect need q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

end Rank2.Internal.Cut

