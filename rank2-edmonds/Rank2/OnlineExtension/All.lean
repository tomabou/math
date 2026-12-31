import Rank2.OnlineExtension.Cost

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- The machine reads the characteristic and supplies its own
alphabet. Its cost has no parameter for the input field or the number
of distinct input coefficients. -/
def install (T : Lift) (F : Family c) : Engine :=
  fun full m _K _ _ h B => run T (F full m) h B

theorem assemble {T : Lift} {F : Family c} {A : ℝ} (ht : Tower T C r)
    (hf : Rated F δ A P) (hA : 0 < A) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (D : ℝ) (R : ℕ[X]), 0 < D ∧ Works (install T F) (δ+δ) D R := by
  obtain ⟨D,hD,hT⟩ := total_bound hc hδ hA C r
  obtain ⟨Q,hQ⟩ := direct_height P c
  refine ⟨D,P+Q,hD,⟨?_,?_⟩⟩
  · intro full m K _ _ h g z
    obtain ⟨w,hs,_⟩ := hf full m
    exact run_same T hs h g z
  intro full m
  obtain ⟨w,hs,hw⟩ := hf full m
  refine ⟨_,hT full m w hw,?_⟩
  intro K _ _ g b B hb
  apply (run_ok ht hs hb).mono le_rfl
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (eval_mono P (by omega : m+0 ≤ m+b)) (hQ m b)

/-- Field-independent online rank maximization and inclusion-minimal
support recovery on the compressed input. The additional logarithmic
costs are absorbed into the prescribed exponent slack. -/
theorem all (h : OnlineMeso.AllPhases) (ht : TowerReady) (hε : 0 < ε) :
    Target ε := by
  obtain ⟨T,C,r,hT⟩ := ht
  obtain ⟨c,F,A,P,hc,hA,hf⟩ := ready h (half_pos hε)
  obtain ⟨D,R,hD,hR⟩ := assemble hT hf hA hc (half_pos hε)
  rw [add_halves] at hR
  exact ⟨_,_,_,hD,hR⟩

end Rank2.OnlineExtension
