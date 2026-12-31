import Rank2.OnlineFast.Tree

/-! Work and height bounds for the implemented product tree. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {d k c m n u : ℕ} {ε D U : ℝ} {P : ℕ[X]}

def Growth (k d c : ℕ) (s D : ℝ) (P : ℕ[X]) :=
  ∀ n : ℕ, ∀ hn : Dyad n, ∃ (w : ℕ), Builds (build k d c n hn) w P ∧ (w:ℝ) ≤ D*(n:ℝ)^s

theorem growth (hs : 1 < 1+ε) (hD : 0 < D) (hc : 0 < c) :
    ∃ U : ℝ, 0 < U ∧ ∀ {k d P}, Family k ε D P → 2*k ≤ d → Growth k d c (1+ε) U P := by
  obtain ⟨U,hu,hbase,hstep⟩ := dilation hs (by norm_num : (0:ℝ) < 2)
    (by positivity : 0 < 8+D*(c:ℝ)^(1+ε))
  refine ⟨U,hu,fun {k d P} hf hd n hn => ?_⟩
  refine dyadic (X := fun n => ∀ hn : Dyad n, ∃ w, Builds (build k d c n hn) w P ∧
    (w:ℝ) ≤ U*(n:ℝ)^(1+ε)) ?_ ?_ hn hn
  · intro h
    rw [build,bisect_one]
    exact ⟨_,root_ok d c P,by simpa using hbase⟩
  · intro m hm ih _
    obtain ⟨w,hp,hw⟩ := ih hm
    obtain ⟨u,hq,hu⟩ := hf d (c*m) hd (Nat.mul_pos hc hm.pos)
    rw [build,bisect_two _ _ hm]
    refine ⟨_,glue_ok hm hp hq,le_trans ?_ (hstep m)⟩
    push_cast
    linarith only [hw,mul_scale hu,growing hs.le hm.pos]

end Rank2.OnlineFast
