import FastLDMI.Odd.Recursion
import FastLDMI.Rebuild.Covector

/-!
# Physical rows before the new basis is applied

For ordinary branches the flat condition gives a bordered line
directly. Its nonzero solution gives the dual block row up to scale
after the specified basis change.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}

section
variable {V : Type} [Fintype V] [DecidableEq V] {A L M : Matrix V V K}
  {D J : Finset V} {f z : V → K} {h i : V} {T R : Change V K}

def response (A : Matrix V V K) (D : Finset V) (f z : V → K) (a : K) :=
  fun j => if j ∈ D then z j else (A *ᵥ z) j + a*f j

theorem response_eq (A : Matrix V V K) (D : Finset V) (f z : V → K) (a : K) :
    response A D f z a = mom (turn K D *ᵥ physicalVec A f z a) := by
  ext j
  rw [turn_mv]
  by_cases w : j ∈ D <;> simp [mom,changeAt,physicalVec,response,w]

theorem response_row (t : BranchChart A L D J h i) (u : Iso R) (v : Iso T)
    (p : Projects T M) (e : R * screen L A = T * turn K D)
    (b : Border A D (L h) z a) (n : z ≠ 0 ∨ a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (M⁻¹)ᵀ *ᵥ response A D (L h) z a =
      c • zBlock (straight (screen L A * graph D 0) J * R⁻¹) i := by
  rw [response_eq]
  exact covector_eq t u v p e b n

end

def Problem.Gives (P : Problem K d p) (Y : Rect K p d) :=
  ∀ i, ∃ z a, Border P.matrix (mask (P.sets i)) (P.rows i) z a ∧ (z ≠ 0 ∨ a ≠ 0) ∧
    Y i = response P.matrix (mask (P.sets i)) (P.rows i) z a

def responses (P : Problem K d p) (x : Solutions K d p) : Rect K p d :=
  of fun i => response P.matrix (mask (P.sets i)) (P.rows i) (x i).1 (x i).2

theorem Problem.Correct.responses (v : P.Correct X) :
    P.Gives (responses P X) := fun i => ⟨_,_,(v i).1,(v i).2,rfl⟩

theorem Problem.Gives.ordinary {Y : Rect K p d} (v : P.Gives Y) (j : Fin p)
    {L M : Sq K d} {h i : Fin d} {T R : Change (Fin d) K}
    (t : BranchChart P.matrix L (mask (P.sets j)) J h i) (r : P.rows j = L h)
    (u : Iso R) (w : Iso T) (s : Projects T M)
    (e : R * screen L P.matrix = T * turn K (mask (P.sets j))) :
    ∃ c : K, c ≠ 0 ∧ (M⁻¹)ᵀ *ᵥ Y j =
      c • zBlock (straight (screen L P.matrix * graph (mask (P.sets j)) 0) J * R⁻¹) i := by
  obtain ⟨z,a,b,n,y⟩ := v j
  rw [r] at b y
  rw [y]
  exact response_row t u w s e b n

end
end FastLDMI.Odd
