import GMP.Solver.Endpoints

/-!
# Stating the result using only a vertex count and a raw endpoint array

The graph and the finite sets occur in the specification. They are not
additional inputs to the procedure. No array-length parameter is required.
-/

namespace GMP.Endpoints

open GMP.Reduction.ArrayCode (load load_eq raw atSlot encode_at encode_size)
variable {n m : ℕ} {a : Array ℕ}

theorem determines_count (h : Valid n m a) : a.size / 4 = m := by
  rw [h.1]
  omega

/-- The correspondence is onto and one-to-one, even for zero vertices. -/
theorem represented (h : Valid n m a) :
    ∃! G : Instance (Fin n) (Fin m), encode G = (n,a) := by
  refine ⟨graph h,roundtrip h,?_⟩
  intro G eq
  have aux : (encode G).2 = a := congrArg Prod.snd eq
  subst a
  exact (graph_encode G).symm

open Execution

/-- The explicit event sequence and the measured return value are
linked on all inputs. The forest and optimality guarantees apply to
every correctly typed array of endpoints. -/
def RawTarget : Prop :=
  ∃ (p : Solver) (q : GraphicProcedure) (C : ℝ), 0 ≤ C ∧
    (∀ x, p.run x = ((q.eval x).1,(q.eval x).2.length)) ∧
    ∀ (n : ℕ) (a : Array ℕ), let m := a.size / 4
    ∀ h : Valid n m a, ∃! z : Log (Array Bool),
      q.eval (n,a) = z ∧ z.1.size = m ∧
      let J := decode m z.1
      (graph h).Feasible J ∧ (∀ K, (graph h).Feasible K → K.card ≤ J.card) ∧
      (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
        (n : ℝ) + m * Real.sqrt n * Real.log (2 * (n : ℝ)))

theorem raw_iff : Target ↔ RawTarget := by
  constructor
  · intro h
    obtain ⟨p,q,solved,eq⟩ := same_execution h
    obtain ⟨C,nn,law⟩ := (solves_iff p).mp solved
    refine ⟨p,q,C,nn,eq,?_⟩
    intro n a m h
    have answer := law n m (graph h)
    rw [roundtrip h,eq] at answer
    exact ⟨_,⟨rfl,answer.1,answer.2.1.1,answer.2.1.2,answer.2.2⟩,fun _ w => w.1.symm⟩
  rintro ⟨p,q,C,nn,eq,law⟩
  refine ⟨p,(solves_iff p).mpr ⟨C,nn,?_⟩⟩
  intro n m G
  specialize law n (encode G).2
  dsimp only at law
  rw [determines_count (encode_valid G)] at law
  obtain ⟨z,⟨out,size,ok,opt,bound⟩,_⟩ := law (encode_valid G)
  rw [graph_encode] at ok opt
  rw [eq,show encode G = (n,(encode G).2) from rfl,out]
  exact ⟨size,⟨ok,opt⟩,bound⟩

end GMP.Endpoints
