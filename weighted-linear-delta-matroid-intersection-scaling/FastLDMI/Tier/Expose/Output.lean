import FastLDMI.Tier.Expose.Material

/-! # The streamed physical square contains all old contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


open Material

def completed (u : Store V K) (A X : Matrix V V K) := Aᵀ*u.B*A + X

theorem factor (e : V ≃ Fin n) (u : Store V K) (b : IsUnit A.det)
    (d : product es = Polar.basis A * slide X) :
    slide (Stream.root e u.B) * block e.symm (product es) =
      Polar.basis (A.submatrix e.symm e.symm) *
        slide ((completed u A X).submatrix e.symm e.symm) := by
  change slide (u.B.submatrix _ _) * _ = _
  rw [←sub_slide (all_span e),←block_mul (all_span e) (all_doubled _),d,
    ←Matrix.mul_assoc,slide_basis b,Matrix.mul_assoc,slide_mul,
    block_mul (all_span e) (all_doubled _),sub_basis (all_span e) (all_linear _) b,
    sub_slide (all_span e)]
  rfl

variable {m₀ n₀ : ℕ}
  {j₀ : Stream.Report V K v.len}

theorem output (r : Stream.Output v (policy s) u Y a b y j₀ m₀ n₀)
    (w : Path s P y M j₀.tape (beginFrom u Y) L)
    (c : Summary s P y M j₀.tape (beginFrom u Y) L A X) :
    (-Frontier.core (Pending.decode j₀.matrix)).submatrix j₀.axis j₀.axis = completed u A X := by
  have e : Stream.mandatory j₀.events j₀.tape.length = ∅ := by
    have k := r.axes
    have d := (w.unchanged r.walk).1
    exact card_eq_zero.mp (by omega)
  have t := r.equations
  rw [e,r.records,chain j₀.axis (Stream.Path.records r.walk) w.ordinary,List.take_length,
    factor j₀.axis u c.track.unit c.action] at t
  rw [read_core t]
  ext i j
  simp only [submatrix_apply,Equiv.symm_apply_apply]

theorem completed_back (u : Store V K) (a : IsUnit A.det) (X : Matrix V V K) :
    u.B = Table.inBasis A (completed u A X - X) := by
  rw [completed,add_sub_cancel_right,Table.inBasis,←Matrix.mul_assoc,←Matrix.mul_assoc,
    ←transpose_mul,mul_nonsing_inv _ a,transpose_one,Matrix.one_mul,Matrix.mul_assoc,
    mul_nonsing_inv _ a,Matrix.mul_one]
end
end FastLDMI.Tier.Expose
