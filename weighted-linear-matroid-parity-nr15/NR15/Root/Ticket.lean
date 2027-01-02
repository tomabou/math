import NR15.Root.Layout
import NR53.PaidSplit

/-! A common accounting interface for the four families of rectangular
calls. The output is charged at the exact exponent assigned to a single
call, uniformly for thin and wide data. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)

inductive Kind
  | factor
  | diagonal
  | ordinary
  | pointer
  | ordinaryWide
  | pointerWide

namespace Kind
variable {k : Kind} {R G : ℕ} {g q p x y : ℝ}

def left (g : ℝ) : Kind → ℝ
  | .factor => 1
  | .diagonal => 1-ell g
  | .ordinary => 1
  | .pointer => 1-g
  | .ordinaryWide => mu g
  | .pointerWide => 1-g-ell g

def right (g q : ℝ) : Kind → ℝ
  | .factor => q
  | .diagonal => 1-ell g
  | .ordinary => mu g
  | .pointer => 1-g-ell g
  | .ordinaryWide => 1
  | .pointerWide => 1-g

def frequency (g : ℝ) : Kind → ℝ
  | .factor => g
  | .diagonal => g+ell g
  | .ordinary => 1-mu g
  | .pointer => 2*g+ell g
  | .ordinaryWide => 1-mu g
  | .pointerWide => 2*g+ell g

theorem swap (x y q : ℝ) : U x y q = U y x q := by
  have h (i j k : ℝ) : OAI.LinearAlgebra.MatrixExponent.Rectangle.benchmark i j k =
      OAI.LinearAlgebra.MatrixExponent.Rectangle.benchmark j i k := by
    unfold OAI.LinearAlgebra.MatrixExponent.Rectangle.benchmark
    rw [add_comm i j,mul_comm i j,show 4*i*j*k = 4*j*i*k by ring]
  rw [U,U,min_comm x y]
  split
  · exact h .. 
  split <;> split <;> first | exact h .. | linarith | grind

theorem rule (k : Kind) (h : Chart g q p) :
    U (left g k) (right g q k) q ≤ p - frequency g k := by
  cases k
  · exact h.factor
  · simpa [left,right,frequency,sub_sub] using h.diagonal
  · exact h.ordinary
  · simpa [left,right,frequency,sub_sub] using h.pointer
  · rw [left,right,swap]
    exact h.ordinary
  · rw [left,right,swap]
    simpa [frequency,sub_sub] using h.pointer

theorem range (k : Kind) (h : Chart g q p) :
    (0 ≤ left g k ∧ left g k ≤ 1) ∧ (0 ≤ right g q k ∧ right g q k ≤ 1) ∧
      (0 ≤ q ∧ q ≤ 1) ∧ 0 ≤ frequency g k ∧ 1 ≤ p - frequency g k := by
  have := h.gamma
  have := h.high
  have := h.volume
  have := h.low
  have := h.internal
  cases k <;> simp only [left,right,frequency,mu,ell] <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith

end Kind

variable {k : Kind} {R G W n m w : ℕ} {g q p ε : ℝ}

structure Ticket (k : Kind) (R G W n m w : ℕ) (q p : ℝ) : Prop where
  pos : 1 < R
  limit : 0 < G
  chart : Chart (level R G) q p
  band : 0 < w
  row : (w:ℝ) ≤ (R:ℝ)^(k.left (level R G))
  col : (m:ℝ) ≤ (R:ℝ)^(k.right (level R G) q)
  mid : (W:ℝ) ≤ (R:ℝ)^q

def single (R : ℕ) (d p ε : ℝ) := (logFactor R:ℝ) * (R:ℝ)^(p-d+ε)

def fee (k : Kind) (R G n w : ℕ) (p ε : ℝ) :=
  (Bands.count n w:ℝ) * single R (k.frequency (level R G)) p ε

theorem Ticket.item (u : Ticket k R G W n m w q p) (e : 0 < ε) :
    let g := level R G
    let t := single R (k.frequency g) p ε
    (R:ℝ)^(U (k.left g) (k.right g q) q + ε) ≤ t ∧
      (logFactor R:ℝ) ≤ t ∧ t ≤ fee k R G n w p ε := by
  have pos := radix u.pos
  have ⟨_,_,_,_,b⟩ := k.range u.chart
  have log : (1:ℝ) ≤ logFactor R := by exact_mod_cast logFactor_pos R
  refine ⟨(Real.rpow_le_rpow_of_exponent_le pos.le
    (add_le_add_left (k.rule u.chart) ε)).trans ?_,?_,?_⟩
  · exact le_mul_of_one_le_left (by positivity) log
  · exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow pos.le (by linarith))
  · exact le_mul_of_one_le_left (by unfold single; positivity)
      (by exact_mod_cast Bands.count_pos n w)

section
variable {I : Type*} {k : I → Kind} {R G W n m w : I → ℕ} {q p : I → ℝ}

theorem shape (e : 0 < ε)
    (u : ∀ i, Ticket (k i) (R i) (G i) (W i) (n i) (m i) (w i) (q i) (p i)) :
    Bands.Shape R n m W w (fun i => (k i).left (level (R i) (G i)))
      (fun i => (k i).right (level (R i) (G i)) (q i)) q
      (fun i => single (R i) ((k i).frequency (level (R i) (G i))) (p i) ε)
      (fun i => fee (k i) (R i) (G i) (n i) (w i) (p i) ε) 1 ε := by
  have a (i) := (k i).range (u i).chart
  refine ⟨e,fun i => Nat.zero_lt_one.trans (u i).pos,fun i => (u i).band,
    ⟨fun i => (a i).1.1,fun i => by simpa using (a i).1.2,fun i => (u i).row⟩,
    ⟨fun i => (a i).2.1.1,fun i => by simpa using (a i).2.1.2,fun i => (u i).col⟩,
    ⟨fun i => (a i).2.2.1.1,fun i => by simpa using (a i).2.2.1.2,fun i => (u i).mid⟩,
    fun i => ((u i).item e).1,fun i => ((u i).item e).2.1,fun _ => le_rfl⟩
end

end NR15.Root.Short
