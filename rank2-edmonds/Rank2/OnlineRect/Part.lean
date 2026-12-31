import Rank2.OnlineRect.Skinny
import Rank2.Meso.Part

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open Forest.Stripe Meso.Delay Internal
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {ε : ℝ} [Fintype I] [Fintype J] [Address I] [Address J]

noncomputable def part (R : UniformMM.Config) (m n p b a s : ℕ) (r : I → Line m) (l : J → Line m) :=
  (View.core m n p a).showAt
    ((small R (width s)).sum I J (Line a) (steps (width s) (2*b+width s))) r l

def Parts (R : UniformMM.Config) (c : ℕ) (D ε : ℝ) :=
  ∀ (m n p b a s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
      (r : I → Line m) (l : J → Line m), b ≤ width m → a ≤ b →
      s ≤ reach m → Fintype.card I ≤ s → Fintype.card J ≤ s →
      Meso.Delay.Panel (View.core m n p a) r l (part R m n p b a s r l) (partW D ε b s) (partH m c)

theorem parts (hε : 0 < ε) :
    ∃ (R : UniformMM.Config) (c : ℕ) (D : ℝ), 0 < D ∧ Parts R c D ε := by
  obtain ⟨R,c,D,hD,hf⟩ := products hε
  refine ⟨R,c,2*D+104,by positivity,?_⟩
  intro m n p b a s I J _ _ _ _ r l hb ha hs hi hj
  let N := width s
  let M := 2*b+width s
  have hn : 0 < N := by unfold N width;omega
  have hm : N ≤ M := by unfold N M;omega
  obtain ⟨w,hw,ht⟩ := hf N M hn hm
  have hi' : Fintype.card I ≤ N := by unfold N width;omega
  have hj' : Fintype.card J ≤ N := by unfold N width;omega
  have h₁ : Fintype.card (Line a) ≤ M := by rw [line_size];unfold M;omega
  have h₂ : Fintype.card (Line a) ≤ reach m := by rw [line_size];unfold reach;omega
  have h₃ : M ≤ 11*width m := by unfold M;unfold reach width at *;omega
  have h₄ : N ≤ 9*width m := by unfold N;unfold reach width at *;omega
  have h₅ : c*N+M+1 ≤ c*(9*width m)+11*width m+1 := by gcongr
  have hall := (Budget.of_sizes hn le_rfl hm).roll.roll
  have hu : Rated ((small R N).sum I J (Line a) (steps N M)) (reach m) w
      (M*N) (c*(9*width m)+11*width m+1) :=
    ⟨(hw.mbd I J (Line a) hi' hj' h₁).weaken le_rfl h₅,hi.trans hs,hj.trans hs,h₂,
      hall.pos,hi'.trans hall.large,hj'.trans hall.middle,h₁.trans hall.narrow,
      (Nat.mul_le_mul hi' hj').trans hall.outer,(Nat.mul_le_mul hi' h₁).trans hall.left,
      (Nat.mul_le_mul h₁ hj').trans hall.right⟩
  push_cast [M] at ht
  exact ⟨fun K _ _ g z h Y ho => (show_ok hu ho r l).run.weaken (part_cost hε hD ht) le_rfl⟩

end Rank2.OnlineRect

