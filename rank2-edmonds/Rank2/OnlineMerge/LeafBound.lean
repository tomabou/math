import Rank2.OnlineMerge.Leaf
import Rank2.OnlineFast.Radix

/-! Uniform bound and nonvanishing for each one-variable leaf. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast Polynomial
variable {k : ℕ} {ε : ℝ}

def Endpoints (k c r : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d t u : ℕ, (2*k+capacity c)*space t u ≤ d →
    ∃ w, Endpoint (leaf k d t c u r) w P ∧ (w:ℝ) ≤ D*(space t u:ℝ)^(1+ε)

theorem endpoints (r c : ℕ) (h : Radix k ε) :
    ∃ D P, 0 < D ∧ Endpoints k c r ε D P := by
  obtain ⟨D,P,hD,hf⟩ := h.conv
  obtain ⟨V,Q,hV,he⟩ := h.eval
  have hs : 1 < 1+ε := by linarith [h.pos]
  have hc : 0 < Test.size c := Nat.succ_pos _
  obtain ⟨U,hU,hu⟩ := ropes (j:=k) r hs hD hc
  obtain ⟨R,hR⟩ := end_bits P Q r c
  refine ⟨endC r c U V (1+ε),R,by unfold endC; positivity,?_⟩
  intro d t u hd
  have hi := space_pos t u
  have hlo := (Nat.le_mul_of_pos_right _ hi).trans hd
  have hal : capacity c*space t u ≤ d :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd
  have hkd : 2*k ≤ d := by omega
  have hn := dyad (space t u)
  obtain ⟨hln,hhn⟩ := rounded hi
  have hm := dyad (Test.size c * ceiling (space t u))
  have hm' := size_bound c t u
  have hmd := hm'.trans hal
  have ht : t*(u+1) ≤ ceiling (space t u) := by
    apply le_trans _ hln
    unfold space width
    rw [Nat.add_comm u]
    gcongr
    omega
  obtain ⟨w,hp,hw⟩ := hu hf hkd _ hn
  obtain ⟨v,hev,hv⟩ := he d _ hkd hm
  rw [leaf,dite_eq_left hal]
  exact ⟨_,endpoint_ok hn hm.pos hmd (ceiling_bound _) ht hp hev (hR t u _ _ hhn hm'),
    end_work hs.le hU hV hhn hm' hi hw hv⟩

end Rank2.OnlineMerge
