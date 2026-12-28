import GMP.Adaptive.Combine
import GMP.Adaptive.Size

/-! # Simultaneous bound and exact operation count at the adaptive cutoff -/

namespace GMP.Adaptive

open Execution

variable (L : ℕ)

/-- A single program and coefficient for arbitrary input sizes. The
second bound on the allowed region is linear with explicit constant. -/
def Guaranteed : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    (∀ x z, (algorithm L p).Executes x z ↔
      Compact.resume Compact.back p (probe L x) = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (valid : Endpoints.Valid n m a),
      let G := Endpoints.graph valid
      ∃! z : Log Shortcut.Answer, (algorithm L p).Executes (n,a) z ∧
        Good G C z ∧ Priced L G p z ∧
          (allowed G L = true → z.2.length ≤ factor L*(n+m+1))

theorem all_sizes (fixed : Compact.Priced L) : Guaranteed L := by
  obtain ⟨p,C,pos,_,ok⟩ := fixed
  refine ⟨p,charge L+C,add_nonneg (nonnegative L) pos,fun x z => ?_,?_⟩
  · rw [Code.executes_iff,execution]
  intro n m a valid G
  obtain ⟨y,⟨done,size,best,exactCost,cost⟩,_⟩ := ok n m a valid
  have b := combined L (Endpoints.graph valid) p pos (by
    intro w exec
    rw [Endpoints.roundtrip] at exec
    have eq : w = y := ((Code.executes_iff ..).mp exec).symm.trans ((Code.executes_iff ..).mp done)
    rw [eq]
    exact ⟨⟨size,best,cost⟩,exactCost⟩)
  rw [Endpoints.roundtrip] at b
  simp only [Code.executes_iff]
  exact ⟨_,⟨rfl,b⟩,fun _ h => h.1.symm⟩

theorem solve (h : Guaranteed L) : MainStatement := by
  obtain ⟨p,C,pos,_,valid⟩ := h
  apply main_iff.mpr
  refine ⟨algorithm L p,C,pos,?_⟩
  intro n m G
  have t := valid n m (GMP.encode G).2 (Endpoints.encode_valid G)
  rw [Endpoints.graph_encode] at t
  obtain ⟨z,⟨run,⟨size,best,cost⟩,_⟩,_⟩ := t
  exact ⟨z,⟨(Code.executes_iff ..).mp run,size,best,cost.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) pos)⟩,fun _ g =>
      g.1.symm.trans ((Code.executes_iff ..).mp run)⟩

end GMP.Adaptive
