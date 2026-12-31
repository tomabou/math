import Rank2.Merge.Gather
import Rank2.OnlineMerge.Level
import Rank2.OnlineMerge.Execute

/-! Charge one rounding loop against the final copy of the requested
variables. Even a request for no variables has a defined execution. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast OnlineFast Polynomial
variable {k c r C : ℕ} {B : UniformMM.Config} {ε : ℝ}

noncomputable def gather (B : UniformMM.Config) (k d t s c u r M : ℕ) : Proc d t s c u r :=
  tree B k d t c u r (scale c r*M) (ceiling s) (dyad s) s (ceiling_bound s)

def gatherEC (T : Template c) (B : UniformMM.Config) (hk : 2 ≤ k) (d t s u r M : ℕ) :
    EC (gather B k d t s c u r M) 4097 10 := by
  refine roundEC (c:=4096) (a:=8) s ?_
    (read_tree B k d t c u r (scale c r*M) (dyad s) (ceiling_bound s))
  intro i m hi hm
  have h : Dyad m := ⟨i,hi.symm⟩
  have hl : s ≤ m := (ceiling_bound _).trans_eq hm
  exact (treeEC T B hk d t u r (scale c r*M) m h s hl).adjust (by
    subst hm
    rfl)

def All (B : UniformMM.Config) (k c r : ℕ) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ d t s u M : ℕ, (2*k+capacity c)*space t u ≤ d → width s ≤ M → width u ≤ M →
    ∃ w, Gathers (gather B k d t s c u r M) w M P ∧
      (w:ℝ) ≤ D*((width t:ℝ)*M)^(1+ε)*(width s:ℝ)^(5/4+ε)

theorem ceilings (s : ℕ) : ceiling s ≤ 2*width s := by
  by_cases hs : s=0
  · subst s;exact (by decide : 1 ≤ 2)
  · exact (rounded (by omega : 0 < s)).2.trans (by unfold width;omega)

theorem cost (c r : ℕ) (h : Radix k ε) (hB : UniformMM.Solves B C 1 1 1 (9/4+ε)) :
    ∃ D P, 0 < D ∧ All B k c r ε D P := by
  have hε := h.pos
  obtain ⟨D,P,hD,hf⟩ := kits c r hε hB
  obtain ⟨V,Q,hV,he⟩ := endpoints r c h
  have hx : 1 < 5/4+ε := by linarith
  obtain ⟨U,hU,ht⟩ := all_levels hε hx hD hV hf he
  have hc : 0 < scale c r := by unfold scale; positivity
  refine ⟨U*(scale c r:ℝ)^(1+ε)*2^(5/4+ε),bound c r P Q,by positivity,?_⟩
  intro d t s u M hd hs hu
  have hm := Nat.le_mul_of_pos_left M hc
  have hj : Fintype.card (Slot u r) ≤ scale c r*M := by
    rw [card_slots,mul_comm u]
    exact Nat.mul_le_mul (by unfold scale; omega) (by unfold width at hu; omega)
  let n := ceiling s
  have hn := dyad s
  have hhn : n ≤ 2*width s := ceilings s
  have h₀ : s ≤ n := ceiling_bound s
  have hnm : (1+c)*n ≤ scale c r*M := by
    have hh := Nat.mul_le_mul_left (1+c) (hhn.trans (Nat.mul_le_mul_left 2 hs))
    rw [← Nat.mul_assoc,Nat.mul_comm (1+c) 2] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (by unfold scale; omega))
  have hn₀ := Nat.mul_pos (show 0 < 1+c by omega) hn.pos
  obtain ⟨w,hp,hw⟩ := ht d t u _ hd (hu.trans hm) hj n hn _ h₀ hnm
  refine ⟨w,?_,hw.trans ?_⟩
  · intro K _ _ g b h z a hz ha
    have hr (j) := ready_bound hf.forget hn₀ hnm (card_block h₀) hj hz (ha j)
    obtain ⟨y,hy,hyz,hh⟩ := hp K g b _ z a hz hr
    exact ⟨y,hy.weaken le_rfl (budget_le _ _ _ _ _ _ _ (by unfold width at hu; omega)),hyz,hh⟩
  · rw [Nat.cast_mul,mul_left_comm (width t:ℝ),Real.mul_rpow (by positivity) (by positivity)]
    have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n)
      (show (n:ℝ) ≤ 2*(width s:ℝ) by exact_mod_cast hhn) (by linarith : 0 ≤ 5/4+ε)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hh
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh hU.le) (by positivity))
    exact le_of_eq (by ring)

end Rank2.OnlineMerge

