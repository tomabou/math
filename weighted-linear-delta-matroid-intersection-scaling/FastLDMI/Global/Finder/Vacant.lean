import FastLDMI.Global.Finder.Survive

/-! # Strict contacts below a retained positive layer -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


namespace Quiet
variable {A : Matrix V V K} {S' : Table V K} {Q : Rep V K} {q : V → ℤ}
    {z : V → K} {d : Finset V} {u : Arms.Point k K}

structure Vacant (q : V → ℤ) (A : Matrix V V K) : Prop where
  admissible : Respects (-q) q A
  clear : tight q A = 0

theorem vacant (s : Alt A) (w : 0 < l) (p : Respects (-grow q k l) (grow q k l) A)
    (f : tight (grow q k l) A k = 0) : Vacant q A := by
  refine ⟨slide_down s w.le p,?_⟩
  have hub : ∀ j, tight q A k j = 0 := by
    intro j
    by_cases h : j = k
    · simp [h,tight_apply,s.diag]
    simpa [tight_apply,grow,h,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using congrFun f j
  ext i j
  by_cases a : i = k
  · subst i; exact hub _
  by_cases b : j = k
  · subst j; rw [(tight_alt s q).skew,hub,neg_zero]; rfl
  rw [tight_apply,Matrix.zero_apply]
  split
  · by_contra n
    have e := p n
    simp only [Pi.neg_apply,grow,if_neg a,if_neg b] at e
    omega
  rfl

namespace Vacant
variable (t : Vacant q A)
include t

theorem fan {M : Matrix V V K} (p : Respects q q M) : Vacant q (Mᵀ * A * M) := by
  refine ⟨(p.transpose.mul t.admissible).mul p,?_⟩
  rw [tight,(p.transpose.mul t.admissible).lead_mul p,p.transpose.lead_mul t.admissible]
  have a : lead (-q) q A = 0 := t.clear
  rw [a,Matrix.mul_zero,Matrix.zero_mul]

theorem restrict {U : Type} (e : U → V) :
    Vacant (q ∘ e) (A.submatrix e e) := by
  refine ⟨fun {i j} n => t.admissible (i := e i) (j := e j) n,?_⟩
  ext i j
  simpa [tight_apply] using congrArg (fun M : Matrix V V K => M (e i) (e j)) t.clear

end Vacant

end Quiet

end
end FastLDMI.Global.Finder
