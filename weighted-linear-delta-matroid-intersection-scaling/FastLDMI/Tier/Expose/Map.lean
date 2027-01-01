import FastLDMI.Tier.Expose.Arrow

/-! # Global factorization across one ordinary opening -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q p : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem right (t : Span (x.part j) e) (d : j ≠ h) :
    block e L = block e (arrow (write x h l z)) * block e (splice x.m h L N) := by
  have m (i : U) : x.m (e i) ≠ h := fun w => d (Eq.trans (t.mem i).symm w)
  have b : Closed x.m (x.part j) := by intro i k u;unfold State.part;rw [u]
  have row : (F (write x h l z)).submatrix e e = 1 := by
    rw [← restrict_one t]
    ext i k
    have r : e i ≠ h := fun w => m i (by rw [w,o.opened.fixed])
    rw [F,o.hub,fan,submatrix_apply,updateRow_ne r];rfl
  have cell : (contact (write x h l z)).submatrix e e = 0 := by
    ext i k;rw [submatrix_apply,local_contact,if_neg (fun t => m i t.1)];rfl
  have sec : block e (splice x.m h L N) = block e L := by
    exact block_eq t (fun _ _ p _ => if_neg (fun u => d (p.symm.trans u.1)))
  change _ = block e (Polar.basis (F _) * slide (contact _)) * _
  rw [block_mul t (o.aligned_f.basis.split b),sub_basis t (o.aligned_f.split b) o.unit,
    sub_slide t,row,cell,sec,basis_one,slide_zero,Matrix.one_mul,Matrix.one_mul]

theorem map : L = arrow (write x h l z) * splice x.m h L N := by
  classical
  have w := o.aligned.mul (o.grouped.coarser (fun _ _ => o.opened.finer))
  refine Tiny.grouped_eq (g:=x.m) (fun _ _ => o.start.block _ _ trivial trivial) w ?_
  intro j
  have r := Span.subtype (Tiny.partOf x.m j)
  have t : Span (x.part j) (Subtype.val : Subtype (Tiny.partOf x.m j) → V) := by
    have e : x.part j = Tiny.partOf x.m j := by ext; exact Tiny.belongs.symm
    exact e.symm ▸ r
  dsimp only
  rw [block_mul r (o.aligned.split (Tiny.partOf_closed _ _))]
  by_cases d : j = h
  · subst j;exact o.left t
  exact o.right t d

end Opens
end
end FastLDMI.Tier.Expose
