import Rank2.Prime.WeightBudget

/-! Uniform cost of weighted wedge search, including the labelled matrix products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Weight
variable {α : Type} {ε s D : ℝ} {P : Polynomial ℕ} {m h n : α → ℕ}

theorem high_bound (P : Polynomial ℕ) (pm : Poly n m) (ph : Poly n h) :
    Poly n (fun a => Gate.high (m a) (h a) P) := by
  have pt := (Poly.const _ 2).mul (pm.mul pm)
  have pa := ph.staticPart tariff
  exact (pa.envelope (ph.envelope pa)).envelope (Poly.eval P ((ph.add pt).add pa))

theorem ceiling_bound (P : Polynomial ℕ) (pm : Poly n m) (ph : Poly n h) :
    Poly n (fun a => ceiling (m a) (h a) P) := by
  have pt := (high_bound P pm ph).envelope (Poly.const _ (Atomic.roof tariff 0))
  have pa := ph.staticPart charge
  have pb := (ph.staticPart tariff).envelope ((ph.staticPart 7).envelope (pa.envelope pt))
  exact (ph.staticMax frame).envelope (pb.envelope (pa.envelope (Poly.const _ 0)))

theorem bits (P : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ d m h, ceiling m h P ≤ Q.eval (h+d+m) := by
  let n := fun a : ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2
  have ph : Poly n (fun a => a.1) := Poly.basic (fun _ => by unfold n;omega)
  have pm : Poly n (fun a => a.2.2) := Poly.basic (fun _ => by unfold n;omega)
  obtain ⟨Q,hQ⟩ := ceiling_bound P pm ph
  exact ⟨Q,fun d m h => hQ (h,d,m)⟩

structure Bill (ε D : ℝ) where
  size : ℕ
  time : ℕ
  bound : (time:ℝ) ≤ D*(width size : ℝ)^(9/4+ε)

theorem speed (he : 0 < ε) : WeightSpeed ε := by
  obtain ⟨c,D,P,hD,hL⟩ := Star.library_speed he
  obtain ⟨Q,hQ⟩ := bits P
  have hg : Growth (Bill.size (ε := ε) (D := D)) (9/4+ε) Bill.time :=
    ⟨D,hD,fun a => a.bound⟩
  obtain ⟨E,hE,h⟩ := total_growth he hg
  intro r
  refine ⟨c,E,Q,hE,?_⟩
  intro d m hm hd
  have hc : c ≤ d := (Nat.le_mul_of_pos_right c
    (show 0 < width m ^ 2 by unfold width; positivity)).trans hd
  obtain ⟨L,w,h₁,h₂⟩ := hL d m hc
  exact ⟨_,_,correct ⟨0,by omega⟩ h₁ r (slots m) (hQ d m),h ⟨m,w,h₂⟩⟩

end Weight

end Rank2.Prime
