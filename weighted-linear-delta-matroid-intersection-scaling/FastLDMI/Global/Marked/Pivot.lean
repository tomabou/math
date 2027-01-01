import FastLDMI.Global.Marked.Mark
import FastLDMI.Global.Cache.Main

/-! # Materializing a physical pivot using its actual selected support -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Pulse

variable [DecidableEq K] {v : Axis (Axes T I)} {w : MM.Kernels} {ε s t' β γ : ℝ}

def pivot (v : Axis (Axes T I)) (w : MM.Kernels) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) := do
  let p ← Forward.selectedAxes v t d
  let L ← ref (Matrix.of A)
  Forward.pivot v w L p

def pivotRate (β γ ε : ℝ) (N : ℕ) :=
  120 + 2*TimeSplit.factor (MM.Schur.factor β γ ε) ε N

theorem profile (z : MM.Realizes w ε s t' β γ) :
    Series (pivotRate β γ ε) ε := by
  have p : 0 ≤ MM.Schur.factor β γ ε := by
    have := z.schur.pos
    have := z.menu.pos
    unfold MM.Schur.factor
    positivity
  exact ((Series.ceiling p z.positive.le).factor 2).initial 120

private theorem overhead {j : ℕ} :
    4+n*13+1+(2+(96*(n+1)^2+j)) ≤ 120*(n+1)^2+j := by
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2)]

theorem pivot_bound (h : Tier.Service.Size n N M u) (t d : ℕ) :
    120*(n+1)^2 + Forward.pivotCost β γ ε N n (t+2*d) M u .short ≤
      pivotRate β γ ε N * N * M * (M+t+d) := by
  have l : n+1 ≤ N := by have := h.large; omega
  let p := TimeSplit.factor (MM.Schur.factor β γ ε) ε N
  have a : n+1 ≤ M*(M+t+d) := by
    have f := l.trans h.cover
    rw [pow_two] at f
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have b : n+1+M*(t+2*d) ≤ 2*(M*(M+t+d)) := by
    have f := l.trans h.cover
    rw [pow_two] at f
    simp only [Nat.mul_add,Nat.mul_left_comm M 2]
    omega
  unfold Forward.pivotCost Forward.extra pivotRate
  rw [pow_two,← Nat.mul_assoc]
  calc
    _ ≤ 120*N*(M*(M+t+d)) + p*N*(2*(M*(M+t+d))) := by gcongr
    _ = _ := by dsimp only [p]; ring

def Pivots (v : Axis (Axes T I)) (w : MM.Kernels) (M fee : ℕ) : Prop :=
  ∀ {F : Chart T I K} {t d}, Alt F.mat → F.tight t d →
    let p := pivot v w F.mat t d
    F.Step t d p.val ∧ p.time ≤ fee * (M+t.card+d.card)

theorem pivots (h : Tier.Service.Size v.len N M u) (z : MM.Realizes w ε s t' β γ) :
    Pivots (K:=K) v w M (pivotRate β γ ε N*N*M) := by
  intro F t d a e
  have p := Forward.pivot_spec (X:=Matrix.of F.mat) (Cache.sizeScale h z) a e.1.2 .short
  have q : (axes t d).card = t.card+2*d.card := by simp [axes,two_mul]
  rw [q] at p
  have r : (pivot v w F.mat t d).Ensures (Forward.Done (Matrix.of F.mat) (axes t d))
      (pivotRate β γ ε N*N*M*(M+t.card+d.card)) := by
    unfold pivot
    apply Ensures.mono
    · apply Pulse.fixed (Forward.selected_val v t d) (Forward.selected_time v t d)
      apply local_read
      exact p
    exact overhead.trans (pivot_bound h _ _)
  exact ⟨⟨a,r.1.1,r.1.2,e⟩,r.2⟩

end
end FastLDMI.Global.Marked
