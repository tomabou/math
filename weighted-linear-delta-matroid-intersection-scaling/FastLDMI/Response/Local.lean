import FastLDMI.Ground.Prepare
import FastLDMI.Odd.Labels

/-! # Restrictions of the simultaneous bordered equations -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll
noncomputable section
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {D C : Finset V} {e : U → V}
  {z f : V → K} {A : Matrix V V K} {a : K}

abbrev Lists (C : Finset V) (e : U → V) := Span (fun i => i ∈ C) e

namespace Lists
variable (s : Lists C e)
include s

omit s [Fintype V] in
theorem support (b : Supp (C ∩ D) z) : Supp (partOf e D) (z ∘ e) :=
  fun _ h => b _ (fun t => h (partOf_mem.mpr (mem_inter.mp t).2))

omit [DecidableEq U] in
theorem dot (b : Supp (C ∩ D) z) (f : V → K) :
    (f ∘ e) ⬝ᵥ (z ∘ e) = f ⬝ᵥ z :=
  s.sum (fun i => f i * z i) (fun i h => by
    dsimp only; rw [b i (fun u => h (mem_inter.mp u).1),mul_zero])

omit [DecidableEq U] in
theorem image (b : Supp (C ∩ D) z) (A : Matrix V V K) (i : U) :
    (A.submatrix e e *ᵥ (z ∘ e)) i = (A *ᵥ z) (e i) := s.dot b (A _)

theorem local_border (b : Border A (C ∩ D) f z a) :
    Border (A.submatrix e e) (partOf e D) (f ∘ e) (z ∘ e) a := by
  refine ⟨support b.supp,fun i h => ?_,(s.dot b.supp _).trans b.last⟩
  rw [s.image b.supp]
  exact b.eq _ (mem_inter.mpr ⟨s.mem i,partOf_mem.mp h⟩)

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem nonzero (b : Supp (C ∩ D) z) (n : z ≠ 0 ∨ a ≠ 0) : z ∘ e ≠ 0 ∨ a ≠ 0 := by
  refine n.imp (fun u h => u ?_) id
  ext i
  by_cases t : i ∈ C
  · obtain ⟨i,rfl⟩ := s.fill _ t
    exact congrFun h i
  exact b _ (fun w => t (mem_inter.mp w).1)

theorem response (b : Border A (C ∩ D) f z a) :
    Odd.response A (C ∩ D) f z a ∘ e =
      Odd.response (A.submatrix e e) (partOf e D) (f ∘ e) (z ∘ e) a := by
  ext i; simp only [Function.comp_apply,Odd.response,s.image b.supp,mem_inter,
    s.mem i,true_and,partOf_mem]

end Lists

theorem responds {D : Finset V} {i : V} {L : Matrix V V K}
    (l : IsUnit L.det) (b : Border A D (L i) z a) (n : z ≠ 0 ∨ a ≠ 0) :
    Odd.response A D (L i) z a ≠ 0 := by
  intro t
  apply b.nonzero l n
  apply pos_mom
  · ext j
    by_cases h : j ∈ D
    · have e := congrFun t j
      change z j = 0
      simpa [Odd.response,h] using e
    exact b.supp _ h
  ext j
  by_cases h : j ∈ D
  · exact b.eq _ h
  have e := congrFun t j
  change (A *ᵥ z) j + a * L i j = 0
  simpa [Odd.response,h] using e

end
end FastLDMI.Response
