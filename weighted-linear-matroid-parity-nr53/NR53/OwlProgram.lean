import NR53.CraneBound

/-! Compute the permanent bucket table once from the initial stacks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open Phys Phys.BranchOrder
variable {c : BranchOrder.Chart F} {D₀ : ℕ}

theorem paid_directory (A : I → BranchOrder.Chart F) (D₀ : I → ℕ)
    (h : ∀ i, Short (A i) (D₀ i))
    (y : ∀ i, (buildTime (A i) (D₀ i):ℝ) ≤ T i) :
    Paid F (fun i => (A i,D₀ i)) (fun i => directory (A i) (D₀ i)) T := by
  have z := paid_order (F:=F) A D₀ h y
  have b : Budget T := by
    intro i
    apply le_trans _ (y i)
    exact Nat.one_le_cast.mpr (by unfold buildTime;omega)
  have u (i) : ((A i).1.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (by unfold buildTime; omega : (A i).1.1 ≤ buildTime (A i) (D₀ i))).trans (y i)
  let V := fun i => ((A i).1,(bundle (A i) (D₀ i)))
  apply (Paid.input.fst.fst.pair z).seq
  have f := Fixed.var (F:=F) (X:=(ℕ × ℕ) × BranchOrder.Output)
  have k := Fixed.var (F:=F) (X:=((ℕ × ℕ) × BranchOrder.Output) × ℕ)
  have t := (k.snd.lt k.fst.fst.snd).branch k.snd
    (k.fst.fst.snd.inc (k.fst.snd.fst.get k.snd).fst)
  have s := t.congr (g:=fun x => if x.2 < x.1.1.2 then x.2 else
    x.1.1.2 + (x.1.2.1 x.2).1) (by intro x;simp)
  have a := f.fst.fst.payTab (.num 0) s V b u
  have p := (f.fst.fst.pair ((f.fst.snd.inc f.fst.snd).inc (.num 1))).paid V b
  exact p.pair (a.pair Paid.input.snd.snd.snd)

/-! One constructor of the bucket index for all initial dimensions. -/
theorem directory_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (BranchOrder.Chart F × ℕ) Lines) (C : ℕ), ∀ (a : BranchOrder.Chart F) (d : ℕ), Short a d →
      (p.run (a,d)).1 = directory a d ∧ (p.run (a,d)).2 ≤ C*buildTime a d := by
  let Z := {z : BranchOrder.Chart F × ℕ // Short z.1 z.2}
  obtain ⟨p,C,v⟩ := paid_directory (fun i : Z => i.val.1) (fun i => i.val.2)
    (fun i => i.property) (fun _ => le_rfl)
  refine ⟨p,C,fun a d y => ⟨(v ⟨(a,d),y⟩).1,?_⟩⟩
  have q : ((p.run (a,d)).2:ℝ) ≤ (C:ℝ)*(buildTime a d:ℝ) := (v ⟨(a,d),y⟩).2
  exact_mod_cast q

end NR53.Reserve.Borders
