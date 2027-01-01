import FastLDMI.Algorithm
import FastLDMI.Execution.Examples
import FastLDMI.Global.Concrete.Trace

/-!
# Consequences on complete executions

All tests below invoke the same algorithm selected in the main theorem.
No test chooses a procedure based on the size, signs or twists of an input.
-/

open LDMI LDMI.Check
namespace FastLDMI
open Global Global.Concrete Boundary

set_option synthInstance.maxSize 2400

def Certified (a : IntegerAlgorithm) (C ε : ℝ) : Prop :=
  0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, Executes a test J o.1 o.2) ∧
      ∀ s t, Executes a test J s t → IntegerSpec J s ∧
        (t : ℝ) ≤ C * ((n+x+y+1 : ℕ) : ℝ) ^ ((5 : ℝ)/2+ε) *
          Real.log (2 + (maxWeight J : ℝ))

theorem certified (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, Certified a C ε :=
  integer_five_halves ε hε

variable {a : IntegerAlgorithm} {C ε : ℝ} {K : Type} [Field K]
  {z z' : K → Bool} {n x y t : ℕ} {s : LDMI.Result n x y} {J : IntegerInput n x y K}

theorem Executes.test_irrelevant (u : ZeroOracle z) (v : ZeroOracle z') :
    Executes a u J s t ↔ Executes a v J s t := by
  have e : z = z' := funext fun i => Bool.eq_iff_iff.mpr ((u i).trans (v i).symm)
  subst z'
  rfl

theorem Executes.paid_setup {test : ZeroOracle z} (h : Executes a test J s t) :
    (prepareDims (compiled a).degree n x y).ticks < t := by
  obtain ⟨p,_,rfl⟩ := h
  exact Nat.lt_add_right _ (Nat.lt_succ_self _)

/-- Every correct zero oracle gives the same observation, including time. -/
def Observed (a : IntegerAlgorithm) (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (t : ℕ) : Prop :=
  ∀ z (test : ZeroOracle z) r k, Executes a test J r k ↔ r = s ∧ k = t

theorem Certified.observe (g : Certified a C ε) (h : IsSkew J) :
    ∃ s t, Observed a J s t ∧ IntegerSpec J s ∧
      (prepareDims (compiled a).degree n x y).ticks < t ∧
      (t : ℝ) ≤ C * ((n+x+y+1 : ℕ) : ℝ) ^ ((5 : ℝ)/2+ε) *
        Real.log (2 + (maxWeight J : ℝ)) := by
  classical
  let z₀ : K → Bool := fun k => decide (k = 0)
  have u : ZeroOracle z₀ := fun _ => decide_eq_true_iff
  obtain ⟨⟨⟨s,t⟩,d,b⟩,f⟩ := g.2 K z₀ u n x y J h
  obtain ⟨v,l⟩ := f s t d
  refine ⟨s,t,?_,v,Executes.paid_setup d,l⟩
  intro z test r k
  rw [Executes.test_irrelevant test u]
  constructor
  · intro e
    exact Prod.mk.inj (b (r,k) e)
  · rintro ⟨rfl,rfl⟩
    exact d

theorem Certified.digits (g : Certified a C ε) (h : IsSkew J) (test : ZeroOracle z) :
    letI := test.equality
    ∃ c : Reduction.Physical.Costs n x y, ∃ s t,
      Observed a J s t ∧ IntegerSpec J s ∧
      (∀ r k, (compiled a).expanded test J c r k ↔ r = s ∧ k = t) := by
  letI := test.equality
  obtain ⟨s,t,o,b,_⟩ := g.observe h
  obtain ⟨c,_,_,u⟩ := (compiled a).weight_trace test J h
  exact ⟨c,s,t,o,b,fun r k => (u r k).symm.trans (o z test r k)⟩

theorem Certified.forced (g : Certified a C ε)
    (l : Finset (Fin n ⊕ Fin x)) (r : Finset (Fin n ⊕ Fin y)) (w : Fin n → ℤ) :
    ∃ t, Observed a (Boundary.forced K l r w)
      (if l.toLeft = r.toLeft then some (l.toLeft,l.toRight,r.toRight) else none) t := by
  obtain ⟨s,t,h,p,_⟩ := g.observe (forced_input (K:=K) (l:=l) (r:=r) (w:=w))
  rw [forced_result p] at h
  exact ⟨t,h⟩

theorem Certified.free (g : Certified a C ε)
    (l : Finset (Fin n ⊕ Fin x)) (r : Finset (Fin n ⊕ Fin y)) (w : Fin n → ℤ)
    (two : (1 : K) + 1 = 0) :
    ∃ p t, Observed a (Boundary.free K l r w) (some p) t ∧
      (∀ i, 0 < w i → i ∈ p.1) ∧ (∀ i, w i < 0 → i ∉ p.1) := by
  obtain ⟨s,t,h,b,_⟩ := g.observe (free_input (l:=l) (r:=r) (w:=w) two)
  obtain ⟨p,rfl,y⟩ := free_result b
  exact ⟨p,t,h,y⟩

theorem Certified.empty (g : Certified a C ε) (I : IntegerInput 0 0 0 K) :
    ∃ t, 0 < t ∧ Observed a I (some (∅,∅,∅)) t := by
  have h : IsSkew I := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  obtain ⟨s,t,o,p,u,_⟩ := g.observe h
  rw [Boundary.empty p] at o
  exact ⟨t,(Nat.zero_le _).trans_lt u,o⟩

end FastLDMI
