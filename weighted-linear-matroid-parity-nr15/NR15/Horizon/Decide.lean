import NR15.Horizon.Allowance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon.Frame
variable (g : Frame u b c D D' t a₁) (r₁ : j ≤ tests t + 1)
include g r₁
variable (z₀ : Settled (part b c a₁ j) D' mask)
    (q : Chosen (keep (part b c a₁ j) mask) D' (deck t a₁ j) P i v₀)
    (stop : i = 0 → j = tests t+1)
include z₀ q
theorem failed (e : i = 0) : P = ∅ ∧ ∀ k < min j (tests t), denied c D' t k := by
  rcases (q.raw z₀).correct with ⟨_,u,m⟩|⟨l,_,v,_⟩
  · exact ⟨u,fun _ y => (g.same r₁ y).deny (m _ y)⟩
  omega

omit z₀ in
theorem earlier : i = 0 ∨ i ≤ min j (tests t) := by
  rcases q.correct with h|⟨l,u,v,_⟩
  · exact .inl h.1
  exact .inr (v.symm ▸ Nat.succ_le_of_lt u)

include stop
theorem done :
    Found b c D' t P i v₀ a₁ (cutAt b a₁ j) mask := by
  have h : receipt t i < j := by
    rw [receipt]
    split
    · next e => rw [stop e];omega
    have r := g.earlier r₁ q;omega
  have z : ∀ k, k < min j (tests t) → k < tests t := fun _ l => (lt_min_iff.mp l).2
  refine ⟨⟨?_,q.result,q.listed,q.marked⟩,(g.range r₁).1,(g.range r₁).2,
    ⟨j-1,by omega,by omega,by rw [cutAt,ite_eq_right (by omega)]⟩,
    fun v => by rw [stop v];simp [cutAt,g.correct.last],z₀,⟨?_,q.result,q.listed,q.marked⟩⟩
  · rcases (q.raw z₀).correct with ⟨e,u,l⟩|⟨k,p₁,e,v,y⟩
    · refine .inl ⟨e,u,fun k p₁ => ?_⟩
      have w₁ : k < min j (tests t) := by rw [stop e];omega
      exact (g.same r₁ w₁).deny (l _ w₁)
    exact .inr ⟨k,z _ p₁,e,fun _ l => (g.same r₁ (lt_trans l p₁)).deny (v _ l),
      (g.same r₁ p₁).best y⟩
  rcases q.correct with ⟨e,u,l⟩|⟨k,p₁,e,v,y⟩
  · exact .inl ⟨e,u,fun k r => l k (show k < min j (tests t) by rw [stop e];omega)⟩
  exact .inr ⟨k,z _ p₁,e,v,y⟩
end Horizon.Frame

end NR15.Gate
