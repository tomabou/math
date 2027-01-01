import FastLDMI.Global.Cache.Driver

/-! # Compact principal pivots on the padded table -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


def pivotRate (q : Arithmetic ε) (N : ℕ) :=
  (200 + 4*exchangeRate q N) * (pad N)^2

theorem pivot_series (q : Arithmetic ε) : Series (pivotRate q) ε :=
  (((exchange_series q).factor 4).initial 200).right (pad_series.logPow 2)

theorem pivotScale (q : Arithmetic ε) (p : 0 < k)
    (z : k+2 ≤ pad N*N) (b : N ≤ M^2) :
    Redo.Scale q.kernels ε q.wide q.thin q.schur q.menu k k (scale N) 0
      (2*pad N*M) (scale N) 1 := by
  refine ⟨q.valid,p,z.trans (Nat.mul_le_mul_right _ ?_),le_rfl,?_,
    Nat.le_self_pow (by decide) _,by decide,.inl (Nat.zero_le _)⟩
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  · rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul_left _ b

theorem pivot_bound (q : Arithmetic ε) (z : n+1 ≤ pad N*N) (p : N ≤ M^2) (j k : ℕ) :
    200*(n+1)^2 + Forward.pivotCost q.schur q.menu ε (scale N) n
      (j+2*k) (2*pad N*M) (scale N) .short ≤
        pivotRate q N*N*M*(M+j+k) := by
  let a := pad N
  have f : n+1 ≤ a*M*M := z.trans ((Nat.mul_le_mul_left _ p).trans_eq (by rw [pow_two,Nat.mul_assoc]))
  have u : n+1 ≤ a*M*(M+j+k) :=
    f.trans (Nat.mul_le_mul_left _ (by omega))
  have v : n+1 + 2*a*M*(j+2*k) ≤ 4*(a*M*(M+j+k)) := by
    nlinarith only [f,Nat.zero_le (a*M*M),Nat.zero_le (a*M*j)]
  rw [pow_two]
  calc
    _ ≤ 200*(a*N*(a*M*(M+j+k))) + exchangeRate q N * (a*N) * (4*(a*M*(M+j+k))) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul z u))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ z) v)
    _ = _ := by unfold pivotRate; dsimp only [a]; ring

theorem pivot_call (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀)
    {F Q : Chart (Term m i) (Fin i) K} {t d} (s : F.Step t d Q.mat) :
    let r := rig q K h
    ∃ j, CorrectShift r.device (plant F) (plant Q) (FastLDMI.axes t d)
      (r.turn (FastLDMI.axes t d)) j ∧
      j ≤ pivotRate q N*N*d₀.M*(d₀.M+t.card+d.card) := by
  have a : (both m i).len ≤ N := by have := h.size.large;omega
  have v := h.size.pos.trans_le (enough a)
  have b := length_bound a h.pos
  have p := pivotScale q v b h.size.cover
  have g := (verified q K h).ok.basis
  refine ⟨_,shift_pivot (P:=plant F) (Q:=plant Q) g p s.pivot s.alt s.newAlt,?_⟩
  rw [show (FastLDMI.axes t d).card = t.card + 2*d.card by simp [FastLDMI.axes,two_mul]]
  exact pivot_bound q ((Nat.le_succ _).trans b) h.size.cover _ _

end SizePlan

end
end FastLDMI.Global.Cache
