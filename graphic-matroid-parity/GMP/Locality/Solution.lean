import GMP.Locality.First
import GMP.Locality.Change

/-!
# A simultaneous guarantee for the actual screened solver

The conclusion includes the endpoint scan, its scalar load count and
an independent statement of sensitivity for every forest input.
No extra layout hypothesis appears here.
-/

namespace GMP.Execution.Locality

open List

/-- Every endpoint has a legal single-position replacement that
changes the output mask on an input where every pair can be used. -/
def Sensitive (p : GraphicCode) (n m : ℕ) (a : Array ℕ) (z : Log (Array Bool)) : Prop :=
  ∀ i, i < 4*m → ∃ b : Array ℕ, Endpoints.Valid n m b ∧
    (∀ j, j ≠ i → a[j]? = b[j]?) ∧ z.1 ≠ (p.eval (n,b)).1

def Profile : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    (∀ x z, p.Executes x z ↔ p.eval x = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log (Array Bool), p.Executes (n,a) z ∧
        z.1.size = m ∧ (Endpoints.graph h).Maximum (GMP.decode m z.1) ∧
        (z.2.length : ℝ) ≤ C * GMP.allowance n m ∧
        (∀ t, Screen.probe (n,a) = some t → t = z) ∧
        First.pass a m <+ z.2 ∧ 4*m ≤ z.2.count .load ∧
        ((Endpoints.graph h).Feasible Finset.univ → Sensitive p n m a z)

private theorem sensitive {n m : ℕ} {a : Array ℕ} (p : GraphicCode)
    (correct : ∀ H : Instance (Fin n) (Fin m), H.Maximum (GMP.decode m (p.eval (GMP.encode H)).1))
    {z : Log (Array Bool)} (eq : p.eval (n,a) = z) (valid : Endpoints.Valid n m a)
    (forest : (Endpoints.graph valid).Feasible Finset.univ) :
    Sensitive p n m a z := by
  have h := necessary (fun x => (p.eval x).1) correct _ forest
  simp only [Endpoints.roundtrip valid,eq] at h
  exact h

/-- This is the same compilation and the same constant as in
`Screen.Guaranteed`. -/
theorem profile (h : Screen.Guaranteed) : Profile := by
  obtain ⟨p,C,pos,solve⟩ := h
  refine ⟨Screen.compile p,C,pos,(Screen.compile p).executes_iff,?_⟩
  intro n m a valid
  have correct (H : Instance (Fin n) (Fin m)) :
      H.Maximum (GMP.decode m ((Screen.compile p).eval (GMP.encode H)).1) := by
    obtain ⟨z,⟨eq,_,win,_⟩,_⟩ := solve n m H
    rw [eq]
    exact win
  have good := solve n m (Endpoints.graph valid)
  rw [Endpoints.roundtrip valid] at good
  obtain ⟨z,⟨eq,len,win,price,report⟩,_⟩ := good
  have exec := ((Screen.compile p).executes_iff _ _).mpr eq
  refine ⟨z,⟨exec,len,win,price,report,?_,First.mandatory p valid exec,
    sensitive _ correct eq valid⟩,?_⟩
  · have order := First.compiled p (n,a)
    simpa only [valid.1,Nat.mul_div_cancel_left _ (by decide : 0 < 4),eq] using order
  intro y hy
  exact (((Screen.compile p).executes_iff _ _).mp hy.1).symm.trans eq

end GMP.Execution.Locality
