import NR15.Laurel.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

variable {D : Postorder.Job F} {e : Fin n ≃ Fin D.width}

theorem build (w : D.width = n) (v : ∀ i, (e i).val = i.val)
    (h : y.tape = D.refreshed)
    (a : ∀ b < x.count, Law n x b) (j : ∀ b < y.count, Law n y b)
    (p : (Refill.tag x n).Span 0 x.count Z) (g : Vote.Rated y n)
    (f : (Refill.tag x n).Feed Δ π H (D.session e)) :
    Run x y (D.session e) := by
  have q : D.count = x.count := f.len
  have b : x.count = y.count := q.symm.trans (congrArg Prod.fst h).symm
  have u (k : ℕ) (d : k < x.count) :
      y.flags k = ((D.solve.1.1 k).1,fun _ => 0,(D.actions k).2.1,
        (D.actions k).2.2,(D.actions k).1) := by
    change y.tape.2.1.2 k = _
    rw [h,Postorder.Job.refreshed,Postorder.Job.newFlags]
    simp only [tab_in _ _ (d.trans_eq q.symm)]
  have t (k : ℕ) (d : k < x.count) (i : Fin n) :
      (D.session e).group k i ↔ i ∈ arm n y k := by
    change (D.actions k).1 (e i).val = true ↔ (y.flags k).2.2.2.2 i.val = true
    rw [v,u _ d]
  refine ⟨q,w,v,b,a,fun _ d => j _ (d.trans_eq b),?_,g,?_,?_,?_,t,?_,?_,?_⟩
  · intro b k r s i l q
    exact (p.nested b k (Nat.zero_le _) r s).resolve_right (fun z => z i l q)
  · intro k d;rw [u _ d];rfl
  · intro k d i
    change y.tape.2.2 k i.val = _
    rw [h]
    change D.newCols k i.val = _
    rw [Postorder.Job.newCols,rectangle_in _ (d.trans_eq q.symm) (i.isLt.trans_eq w.symm)]
    rfl
  · intro k d
    exact Set.ext fun i => (t k d i).symm.trans (f.area k d i)
  · intro k d
    rw [u _ d]
    exact f.time k d
  · intro k d;rw [u _ d];rfl
  intro k d;rw [u _ d];rfl


end NR15.Laurel
