import Rank2.PivotLocal.Enter

/-! Monotonicity of elimination peak bounds in the ambient size. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}

namespace Increase
open Elim

theorem volume (h : n ≤ N) (hb : b ≤ a) : vol n b ≤ vol N a :=
  Nat.mul_le_mul hb (Nat.mul_le_mul h h)

theorem inverse (h : n ≤ N) (hb : b ≤ a) : invH n b ≤ invH N a := by
  have hd : detH n (vol n b) ≤ detH N (vol N a) :=
    Nat.add_le_add (Nat.mul_le_mul (volume h hb) h) (Nat.mul_le_mul h h)
  exact Nat.add_le_add_right (Nat.add_le_add hd hd) _

theorem product (h : n ≤ N) (hb : b ≤ a) {u v : ℕ} (hc : u ≤ v) :
    prodH n H b u ≤ prodH N H a v :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hb hc) (volume h hb)) (volume h hc)) _) _

theorem times (h : n ≤ N) (hb : b ≤ a) {u v : ℕ} (hc : u ≤ v) :
    multH n b u ≤ multH N a v :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (volume h hb) (volume h hc)) h) _

theorem peak (h : n ≤ N) (b H : ℕ) : peakBound n b H ≤ peakBound N b H := by
  have h₀ : b ≤ b := le_rfl
  have hu : uBound n b ≤ uBound N b :=
    Nat.add_le_add_right (Nat.add_le_add h₀ (times h (times h h₀ (inverse h h₀)) h₀)) _
  have hv := inverse h hu
  have hz := product h hu hv (H := H)
  have hp := product h hz hu (H := H)
  have hs : sBound n b H ≤ sBound N b H := Nat.add_le_add_right (Nat.add_le_add hu hp) _
  have hl : liftBound n b H ≤ liftBound N b H :=
    Nat.add_le_add_right (Nat.add_le_add hv (product h hv hz)) _
  have hm : mergeBound n b H ≤ mergeBound N b H :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hv (product h hl hz)) _) hl
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hs hm) hu) _

theorem limit_mono (h : n ≤ N) (b H : ℕ) : limit n b H ≤ limit N b H :=
  Nat.add_le_add (Nat.add_le_add_right (volume h le_rfl) _) (peak h _ _)

theorem gauss {I J : Type} [Fintype I] [Fintype J] {q : Solve I J}
    (h : Gauss q w n H) (hw : w ≤ t) (hn : n ≤ N) : Gauss q t N H := by
  intro K _ _ g b A ha
  obtain ⟨r,Q,hq,hQ⟩ := h K g b A ha
  exact ⟨r,Q,hq.weaken hw (limit_mono hn b H),hQ⟩

end Increase
end Rank2.PivotLocal
