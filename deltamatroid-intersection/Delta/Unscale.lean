module

public import Delta.Pointwise

/-! Normalization and assembly of the overlapping blocks. -/
@[expose] public section

namespace Delta
open Polynomial Matrix View
noncomputable section

variable {F W : Type*} [Field F] {Γ : View W F} {r : Rate}
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b c n d a ρ m t : ℕ}

theorem literal (n : ℕ) : Build r Γ n fun _ => (n : F) := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact Γ.zero.build
  | succ n ih =>
    exact (ih.plus (Γ.one.build (n := 0))).congr fun w _ => by simp

namespace Fourier

theorem unscale {A : W → Matrix I K F[X]} (hr : Radix ρ) (hm : 0 < m) (hn : (n : F) ≠ 0)
    (num : Γ.Has fun _ => (n : F))
    (ha : Table Γ fun w => (A w).map (fun p => project F ρ m ((n:F[X])*p)))
    (hb : ∀ w, Γ.live w → Short (A w) m) :
    BuildP r Γ (m*(Fintype.card I*Fintype.card K*2)) A := by
  refine tabulate hb ?_
  intro k hk
  apply matrix
  intro i j
  obtain ⟨p,hp,bp⟩ := ha i j
  refine (((hp k).minus (hp (k+m*(ρ-1)))).ratio (num.build (n := 0))).congr ?_
  intro w hw
  have bs : ((n:F[X])*A w i j).natDegree < m :=
    natDegree_mul_le.trans_lt (by rw [natDegree_natCast,zero_add]; exact hb w hw _ _)
  have hv := recover_coeff hr hm (bp w hw).1 bs (bp w hw).2 k hk
  rw [hv,coeff_natCast_mul,mul_div_cancel_left₀ _ hn]
  rfl

theorem normalize {A : W → Fin n → Matrix I K F[X]} (hr : Radix ρ) (hm : 0 < m)
    (hn : (n : F) ≠ 0) (hi : Fintype.card I ≤ b) (hk : Fintype.card K ≤ b)
    (ha : ∀ l, Table Γ fun w => (A w l).map (fun p => project F ρ m ((n:F[X])*p)))
    (hb : ∀ w, Γ.live w → ∀ l, Short (A w l) m) :
    Plan r Γ (n+n*(m*(b*b*2))) fun Δ => ∀ l, Δ.HasP (fun w => A w l) := by
  refine (literal n).bind ?_
  intro Δ e u
  have z := Plan.uniform (P := fun l Λ => Λ.HasP (fun w => A w l)) (n := m*(b*b*2))
    (fun _ _ _ d v => v.mono d) fun l => (unscale hr hm hn u ((ha l).mono e)
      (A := fun w => A w l) (r := r) (fun w hw => hb w (e.1 w hw) _)).weaken
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hk)))
  rwa [Fintype.card_fin] at z

variable {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]}

theorem join {d : ℕ} (hd : 0 < d) (h : d ≤ a*a) (hp : 0 < a) (hn : a+a ≤ n)
    (hi : Fintype.card I ≤ b) (hk : Fintype.card K ≤ b)
    (ba : ∀ w, Γ.live w → Short (A w) d) (bb : ∀ w, Γ.live w → Short (B w) d)
    (v : ∀ l, Γ.HasP (fun w => conv (blocks n a (A w)) (blocks n a (B w)) l)) :
    BuildP r Γ ((d+d)*(b*b*3)) fun w => A w * B w := by
  refine tabulate (fun w hw => (ba w hw).mul (bb w hw) hd) ?_
  intro k _
  refine Plan.weaken ?_ (Nat.mul_le_mul_right 3 (Nat.mul_le_mul hi hk))
  apply matrix
  intro i j
  refine (readOverlap (A := fun l : Fin n => fun w =>
    conv (blocks n a (A w)) (blocks n a (B w)) l i j) hp k (fun l => v l i j)
    (fun w _ l => (conv_short n hp (A w) (B w) l i j).le)).congr ?_
  intro w hw
  exact congrArg (fun p : F[X] => p.coeff k) (assemble_conv hp hn
    (fun i j => (ba w hw i j).trans_le h) (fun i j => (bb w hw i j).trans_le h) i j)

theorem combine (hr : Radix ρ) (hm : 0 < m) (ht : ρ^t = m*ρ) (hn : (↑(ρ^t : ℕ) : F) ≠ 0)
    (hd : 0 < d) (h : d ≤ a*a) (hp : 0 < a) (hl : a+a ≤ m)
    (ih : MulAt W F r b (ρ^t) c) :
    MulAt W F r b d (stages b c ρ m t +
      ((ρ^t + ρ^t*(m*(b*b*2))) + (d+d)*(b*b*3))) := by
  intro I J K _ _ _ Γ A B hi hj hk ha hb ba bb
  have hx := Nat.le_mul_of_pos_right m hr.pos
  have h₁ : a+a ≤ ρ^t := by omega
  have h₂ := inverse_stage hr hm ht hp h₁ ih hi hj hk ha hb
    (fun w hw i j => (ba w hw i j).trans_le h) (fun w hw i j => (bb w hw i j).trans_le h)
  refine h₂.bind ?_
  intro Δ e p
  let U := fun w => conv (blocks (ρ^t) a (A w)) (blocks (ρ^t) a (B w))
  refine (normalize (A := U) hr hm hn hi hk p (fun w _ l i j =>
    (conv_short _ hp (A w) (B w) l i j).trans_le hl)).bind ?_
  intro Λ f z
  exact join hd h hp h₁ hi hk (fun w hw => ba w ((e.trans f).1 w hw))
    (fun w hw => bb w ((e.trans f).1 w hw)) z

end Fourier
end
end Delta
