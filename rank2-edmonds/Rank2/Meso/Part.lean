import Rank2.Meso.Panels
import Rank2.Meso.Tools

/-! When both panel dimensions are small, split the long inner axis into blocks. This avoids a charge for the whole ambient dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]
    {W : Wire} {z : W K} {r : U → I} {l : V → J}
    {i j v₀ t₀ w' N : ℕ}

def partH (m c : ℕ) := panelH (reach m) (c*(9*width m)+11*width m+1)

theorem part_cost (hε : 0 < ε) (hD : 0 < D)
    (hw : (w:ℝ) ≤ D*(2*b+(width s:ℝ))*(width s:ℝ)^(5/4+ε)) :
    panelW w ((2*b+width s)*width s) ≤ partW (2*D+104) ε b s := by
  have hx : (width s:ℝ) ≤ (width s:ℝ)^(5/4+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ width s by exact_mod_cast (Nat.le_add_right 1 s))
      (by linarith : (1:ℝ) ≤ 5/4+ε)
  have hi := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2*b+width s)
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  unfold panelW
  push_cast
  linarith only [hw,hi,show (0:ℝ) ≤ (D+52)*width s*(width s:ℝ)^(5/4+ε) by positivity]

def Parts (c : ℕ) (D ε : ℝ) :=
  ∀ (m n p b a s : ℕ) (I J : Type) [Fintype I] [Fintype J]
      (r : I → Line m) (l : J → Line m), b ≤ width m → a ≤ b →
      s ≤ reach m → Fintype.card I ≤ s → Fintype.card J ≤ s →
      ∃ q, Panel (View.core m n p a) r l q (partW D ε b s) (partH m c)

theorem parts (hε : 0 < ε) :
    ∃ (c : ℕ) (D : ℝ), 0 < D ∧ Parts c D ε := by
  obtain ⟨c,D,hD,hf⟩ := Strip.products hε
  refine ⟨c,2*D+104,by positivity,?_⟩
  intro m n p b a s I J _ _ r l hb ha hs hi hj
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
  have hr := rate (hw.mbd.weaken le_rfl h₅) (Budget.of_sizes hn le_rfl hm).roll.roll
    hi' hj' h₁ (hi.trans hs) (hj.trans hs) h₂
  obtain ⟨q,hq⟩ := panel (View.core m n p a) r l hr
  push_cast [M] at ht
  exact ⟨q,hq.weaken (part_cost hε hD ht) (fun _ => le_rfl)⟩

end Delay
end Rank2.Meso
