import GMP.Compact.Budget
import GMP.Compact.Program
import GMP.Compact.Settled

/-!
# The compact implementation on arbitrary graphs

The fixed cutoff concerns only the four tests. A single continuation
serves every input and runs only after an inconclusive nonempty pass.
The measured run includes any recovery of the original pair labels.
-/

namespace GMP.Compact

open Execution

variable (L : ℕ)

def Sized (p : GraphicCode) : Prop :=
  ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)), (innerBody L p (GMP.encode G)).1.size = m

def Guaranteed : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧ Sized L p ∧
    (∀ x z, (algorithm L p).Executes x z ↔ resume back p (probe L x) = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log Shortcut.Answer, (algorithm L p).Executes (n,a) z ∧
        z.1.size = m ∧ (Endpoints.graph h).Maximum (GMP.decode m z.1) ∧
        (z.2.length : ℝ) ≤ C * Simplified.rate (Endpoints.graph h)

theorem erased (p : GraphicCode) (x : GMP.Input) :
    erase ((algorithm L p).eval x) = outer (innerBody L p) x :=
  wrapper_spec _ _

theorem all_sizes (h : Shortcut.Guaranteed (Shortcut.tests L)) : Guaranteed L := by
  obtain ⟨p,C,pos,ok⟩ := h
  have runs (a k : ℕ) (H : Instance (Fin a) (Fin k)) :
      Meets C H (innerBody L p (GMP.encode H)) := by
    have q := ok a k (GMP.encode H).2 (Endpoints.encode_valid H)
    rw [Endpoints.graph_encode] at q
    obtain ⟨z,⟨run,good,_⟩,_⟩ := q
    have e : (Shortcut.compile (Shortcut.tests L) p).eval (GMP.encode H) = z :=
      (Code.executes_iff ..).mp run
    rw [innerBody,e]
    exact good
  have nn : 0 ≤ Reduction.ArrayCode.factor 0 :=
    le_trans (by norm_num) (Reduction.ArrayCode.factor_ge le_rfl)
  refine ⟨p,_,add_nonneg nn pos,fun a k H => (runs a k H).1,fun x z => ?_,?_⟩
  · rw [Code.executes_iff,execution]
  intro n m a valid
  have t := budget (Endpoints.graph valid) (innerBody L p) pos
    (fun _ => runs _ _ (Endpoints.graph valid).pack.reduced)
  change Reduction.ArrayCode.Correct (Endpoints.graph valid)
      (outer (innerBody L p) (GMP.encode (Endpoints.graph valid))) ∧ _ at t
  rw [← erased,Endpoints.roundtrip valid] at t
  simp only [Code.executes_iff]
  exact ⟨_,⟨rfl,t.1.1,t.1.2,t.2⟩,fun _ g => g.1.symm⟩

theorem solve (h : Guaranteed L) : MainStatement := by
  obtain ⟨p,C,pos,_,_,ok⟩ := h
  apply main_iff.mpr
  refine ⟨algorithm L p,C,pos,?_⟩
  intro n m G
  have t := ok n m (GMP.encode G).2 (Endpoints.encode_valid G)
  rw [Endpoints.graph_encode] at t
  obtain ⟨z,⟨run,len,best,price⟩,_⟩ := t
  exact ⟨z,⟨(Code.executes_iff ..).mp run,len,best,price.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) pos)⟩,fun _ g =>
      g.1.symm.trans ((Code.executes_iff ..).mp run)⟩

end GMP.Compact
