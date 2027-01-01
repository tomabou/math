import FastLDMI.TS2.Gauge.Motion
import FastLDMI.TS2.Activation.Trip

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Motion Scan Port

open Gliding Gliding.Transit Gliding.Patch
variable {s₀ d θ u : ℤ} {r : V → Prop} {X Y : Polar.Change V K}

open Epoch Activation

variable (a : Packet P h b₀ f)
    (m : Gate (Tier.plain P) .empty (Dock.all V) {h} 0 u (Dock.ice P.mate {h} y u) X 0 u)
    (r₀ : slide y.B * X = screen L P.mat)
    (v : Safe (Tier.plain P) h)

include a m r₀ v in
theorem walk (w : Trip (Tier.plain P) .empty (Dock.all V) {h} 0 u
    (Dock.ice P.mate {h} y u) X θ z Y A)
    (k : ∀ i, l ≤ y.q i) (j : Bound P h b₀ f d) :
    z.q h = y.q h - θ ∧ Progress f h l d z (A*L) := by
  induction w with
  | zero =>
    refine ⟨by rw [Dock.clean _ _ _ _ _ (mem_singleton_self h),sub_zero],?_⟩
    intro i _
    apply (min_le_left _ _).trans
    change l ≤ Ferry.height u (Dock.idle P.mate {h}) y.q i
    rw [Ferry.height]
    have := k i;have := m.positive
    split <;> omega
  | align p q ih =>
    have t := Dock.restore a.alt m r₀ p
    refine ⟨(Sprint.single_price q.mirror t h a.one).trans ih.1,?_⟩
    rw [Matrix.mul_assoc]
    exact realign a t q ih.2
  | @shift t x H B D p q ih =>
    have b := Dock.restore a.alt m r₀ p
    refine ⟨?_,?_⟩
    · change (advance P.mate x D 1).q h = _
      rw [moving_price (P:=P) q.valid _ (mem_singleton_self h),ih.1]
      omega
    rw [Matrix.mul_assoc]
    exact progress a b q v j ih.2

structure Final (P : Input V K) (h : V) (z : Store V K) (L : Matrix V V K) (c : ℤ) : Prop where
  forest : Arbor.Forest P All z L
  priced : ∀ {b f d}, Packet P h b f → Bound P h b f d → d ≤ c →
    Floor z.q (pull L f) (d + z.q h)

include v in
theorem finish (o : Alt P.mat) (k : ∀ i, l ≤ y.q i)
    (j : Journey P h u y L z) : ∃ M, Final P h z M (l + u - y.q h) := by
  obtain ⟨X,Y,A,m,r,w⟩ := j
  refine ⟨A*L,Dock.restore o m r w,?_⟩
  intro b f d p s t
  obtain ⟨q,x⟩ := walk p m r v w k s
  have e : rate z.q h l d = d + z.q h := min_eq_right (by omega)
  rw [Progress,e] at x
  exact x

end Gauge

end
end FastLDMI.TS2
