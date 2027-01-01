import FastLDMI.Global.Badge.Expose

/-! # Reading the tight table and functional without enumerating heavy pairs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

namespace Ready
variable (d : Ready P C x L X) (a : Surface P C x L)
    (s : Span C e)
include d a s

omit a s in
theorem contained : Contained C X := by
  intro i p j n
  exact (d i p).supported i ⟨p,rfl⟩ j (fun u => n u.1)

theorem view :
    (Tape.table X.physical P.mat).submatrix e e =
      Tape.table (X.physical.submatrix e e) (P.mat.submatrix e e) := by
  have f := d.contained
  rw [Tape.table,Tape.table,s.mat (fun i k j _ n p =>
    mul_eq_zero_of_right _ (show X.physicalᵀ k j = 0 from (f j p k n).2.1)),
    s.mat (fun i k j p n _ => mul_eq_zero_of_left (f i p k n).2.1 _)]
  rfl

theorem contact :
    gram (X.grade.submatrix e e) (cutB e x) =
      tight (X.price ∘ e) (masked (x.m ∘ e) ((Tape.table X.physical P.mat).submatrix e e)) := by
  rw [cutB,← (d.grading a s).table (a.allowed s),a.contact s,d.factors a s,d.view a s]
  rw [expose (a.localMap s) (a.unit s) _ _ (by
    intro i j n
    by_contra t
    exact n (d.blocks (s.mem i) t).2.1)]

theorem functional (z : Branch P C h q M l φ x L) (r : e k = h) (i : U) :
    (X.grade.submatrix e e *ᵥ cutF e x k φ) i =
      if X.price (e i) = x.q h then (X.transform.submatrix e e *ᵥ (φ ∘ e)) i else 0 := by
  split
  · rename_i y
    exact ((d.grading a s).read_at (z.row s r) (i := i) (y.trans (congrArg x.q r.symm))).symm
  rename_i n
  by_contra w
  exact n ((Shadow.support (d.grading a s) rfl w).trans (congrArg x.q r))

end Ready

end
end FastLDMI.Global.Badge
