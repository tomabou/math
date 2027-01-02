import NR15.Flag.LoomSelect

/-! Assemble the two compact factors and evaluate the product.
The fee uses only the selected stage count, not the full depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

theorem paid_group (e : 0 < δ) (a : ι → Group F) :
    Paid F a (group ∘ a) (cost δ ∘ a) := by
  let b := fun i => (a i,select (a i))
  have s := Paid.input.pair ((paid_select a).mono (fun i => part_scan δ (a i)))
  let n := fun i => width (a i)
  let m := fun i => cols (a i).1
  let k := fun i => (select (a i)).1
  let h := cube_tiles e n m k
  have u := h.budget
  have v := Fixed.var (F:=F) (X:=Group F × Ids)
  let g := fun w : ((Group F × Ids) × ℕ) × ℕ =>
    (op w.1.1.1.1 (w.1.1.2.2 w.2) (first w.1.1.1+w.1.2)).2
  let f := fun w : ((Group F × Ids) × ℕ) × ℕ =>
    let t := w.1.1.2.2 w.1.2
    w.1.1.1.1.2.2.1 t (w.1.1.1.1.2.2.2 w.2) (base w.1.1.1 t)
  have l := v.fst.snd.fst.payRect v.snd.fst (show Fixed F g by unfold g;circuit)
    b u h.areas.2.1
  have r := v.snd.fst.payRect v.fst.fst.fst.snd.fst (show Fixed F f by unfold f;circuit)
    b u h.areas.2.2
  exact s.seq (paid_multiply (p:=n) (q:=m) (r:=k) e (fun i => part_mul δ (a i))
    Paid.input.fst.snd.fst Paid.input.fst.fst.fst.snd.fst Paid.input.snd.fst
    (l.mono (fun i => part_mul δ (a i))) (r.mono (fun i => part_mul δ (a i))))

end NR15.Flag.Loom
